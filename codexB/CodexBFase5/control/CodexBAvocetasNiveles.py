"""Reconstruye R876. Verifica R865 y R876 por incidencia de índices.

Se usa el atajo positivo con la entrada en tiempo cero. Para cada
columna se admiten las tres particiones y cuatro relojes independientes.
El control de rango sólo usa flechas que permanecen dentro de la ventana.
"""

import argparse
import ast
from collections import Counter, defaultdict, deque
from pathlib import Path
import re


CRUCES = Path(__file__).resolve().parents[1] / "cruces"
TRES = CRUCES / "CodexBAvocetasCuatroListasParaTresNiveles.lean"
DOS = CRUCES / "CodexBAvocetasVeinticuatroListasHaciaAtras.lean"


def paso(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def trazo(x, k):
    impares = 0
    for _ in range(k):
        impares += x % 2
        x = paso(x)
    return impares, x


def posiciones(orden):
    k, v, i = orden
    salto = 2 ** k * 3 ** v
    return tuple(i + j * salto for j in range(4))


def util(lista, d, z, minimo, tope):
    for k, v, i in lista:
        assert 0 <= k <= tope and 0 <= v <= 2
        assert 0 <= i < 2 ** k * 3 ** v
        peso, _ = trazo(z + d * i, k)
        if not minimo <= v + peso <= 2:
            return False
    return True


def recupera(d, z, r):
    """Elimina la posición más alta en F₂ y conserva los sumandos originales."""
    ordenes = [
        (k, v, i)
        for k in range(6)
        for v in range(3)
        for i in range(2 ** k * 3 ** v)
        if 1 <= v + trazo(z + d * i, k)[0] <= 2
    ]
    ordenes.sort(key=lambda t: posiciones(t)[-1])
    pivotes = {}

    def elimina(fila, usados):
        while fila:
            j = fila.bit_length() - 1
            if j not in pivotes:
                pivotes[j] = fila, usados
                return None
            otra, anteriores = pivotes[j]
            fila ^= otra
            usados ^= anteriores
        return usados

    for j, t in enumerate(ordenes):
        elimina(sum(1 << p for p in posiciones(t)), 1 << j)
    sol = elimina(sum(1 << (r + 8 * j) for j in range(4)), 0)
    assert sol is not None, (d, z, r)
    return [t for j, t in enumerate(ordenes) if sol >> j & 1]


def genera():
    banco = [[] for _ in range(8)]
    for d in sorted({pow(3, w, 32) for w in range(8)}):
        for z in range(32):
            r = -z * pow(d, -1, 8) % 8
            lista = recupera(d, z, r)
            if lista not in banco[r]:
                banco[r].append(lista)
    return banco


def emite(banco):
    for r, grupo in enumerate(banco):
        print(f"def banco{r} : List (List Orden) :=")

        def linea(lista):
            partes = [f"({k},{v},{i})" for k, v, i in lista]
            return "[" + ",\n    ".join(
                ",".join(partes[j:j + 8]) for j in range(0, len(partes), 8)
            ) + "]"

        print("  [" + ",\n   ".join(map(linea, grupo)) + "]\n")
    print("def banco : ℕ → List (List Orden)")
    for r in range(8):
        print(f"  | {r} => banco{r}")
    print("  | _ => []")


def extrae(archivo, nombre):
    texto = archivo.read_text(encoding="utf-8")
    prefijo = "def " + nombre + " : List "
    cuerpo = texto.split(prefijo, 1)[1].split(":=", 1)[1]
    a = re.match(r"[\s\d[(),\]]+", cuerpo)
    return ast.literal_eval(a.group(0).strip())


def extremos(lista):
    veces = Counter(i for t in lista for i in posiciones(t))
    return sorted(i for i in veces if veces[i] % 2)


def coteja(banco):
    simples = [extrae(TRES, s) for s in ("impar", "primera", "segunda", "tercera")]
    assert [extremos(l) for l in simples] == [[3, 7]] + [[2, 6]] * 3
    for d in range(1, 16, 2):
        for z in range(16):
            candidatas = simples[:1] if z % 2 else simples[1:]
            assert any(util(l, d, z, 0, 4) for l in candidatas)
    assert banco == [extrae(DOS, f"banco{r}") for r in range(8)]
    for r, grupo in enumerate(banco):
        for l in grupo:
            assert extremos(l) == [r, r + 8, r + 16, r + 24]
    casos = 0
    for d in range(32):
        if d % 8 not in (1, 3):
            continue
        for z in range(32):
            for r, grupo in enumerate(banco):
                if (d * r + z) % 8 == 0:
                    casos += 1
                    assert any(util(l, d, z, 1, 5) for l in grupo)
    assert casos == 256
    menu = {(r, t) for r, b in enumerate(banco) for l in b for t in l}
    assert len(menu) == 262 and sum(map(len, banco)) == 24
    print("R865, 4 listas y 128 pares de residuos comprobados por multiplicidad.")
    print(f"R876–R883, 24 listas regeneradas, {casos} casos y {len(menu)} órdenes con cociente.")


def proyecta(w, x, banco):
    """Calcula las hijas que quedan tras cancelar las columnas dobles."""
    d = 3 ** w
    r, z = divmod(8 * x, d)
    assert 0 < x < d and x % 3
    lista = next(l for l in banco[r] if util(l, d, z, 1, 5))
    hijas = Counter()
    for t in lista:
        k, v, i = t
        peso, y = trazo(d * i + z, k)
        W = w + v + peso
        assert w < W <= w + 2 and 0 < y < 3 ** W and y % 3
        for j, a in enumerate(posiciones(t)):
            assert trazo(d * a + z, k) == (peso, y + j * 3 ** W)
        hijas[W, y] += 1
    return sorted(a for a, n in hijas.items() if n % 2)


def cierre(d):
    """Hipótesis experimental de un nivel. Fija sólo la respuesta de 1.

    Une las flechas internas. Sustituye cada columna por los componentes
    que toca con multiplicidad impar. Un componente que quede solo debe
    tener la respuesta de 1. Cero pendientes certifica esa instancia.
    """
    n = 4 * d
    padre = list(range(n))

    def raiz(x):
        while x != padre[x]:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x

    for x in range(1, n):
        if x % 3:
            y = paso(x)
            if y < n:
                padre[raiz(x)] = raiz(y)
    uno = raiz(1)
    pendientes = {raiz(x) for x in range(1, n) if x % 3} - {uno}
    inicial = len(pendientes)
    enlaces = defaultdict(list)
    cola = deque()
    for y in range(1, d):
        if y % 3 == 0:
            continue
        grupo = set()
        for j in range(4):
            grupo.symmetric_difference_update({raiz(y + j * d)})
        grupo.discard(uno)
        for x in grupo:
            enlaces[x].append(grupo)
        if len(grupo) == 1:
            cola.append((grupo, 1))
    maximo = 0
    while cola:
        grupo, turno = cola.popleft()
        if not grupo:
            continue
        x, = grupo
        pendientes.remove(x)
        maximo = max(maximo, turno)
        for otra in enlaces[x]:
            otra.remove(x)
            if len(otra) == 1:
                cola.append((otra, turno + 1))
    return inicial, len(pendientes), maximo


def visitas(x, q):
    tabla = {}
    for i in range(q + 1):
        if x in tabla:
            break
        tabla[x] = i
        x = paso(x)
    return tabla


def plazo(d, y, q):
    v = [visitas(y + j * d, q) for j in range(4)]

    def cita(i, j):
        return min((max(v[i][x], v[j][x]) for x in v[i].keys() & v[j].keys()),
                   default=q + 1)

    return min(max(cita(0, 1), cita(2, 3)), max(cita(0, 2), cita(1, 3)),
               max(cita(0, 3), cita(1, 2)))


def nivel(w, q, banco):
    d = 3 ** w
    plazos = {}
    cantidades = []
    for x in range(1, d):
        if x % 3:
            cantidades.append(len(proyecta(w, x, banco)))
            plazos[x] = plazo(d, x, q)
    peor = max(plazos, key=plazos.get)
    limite = plazos[peor]
    return len(plazos), min(cantidades), max(cantidades), limite, peor


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emitir", action="store_true", help="emite las 24 listas de R876")
    parser.add_argument("--altura", type=int, default=8, help="última altura de reuniones")
    parser.add_argument("--plazo", type=int, default=512, help="máximo del reloj individual")
    parser.add_argument("--cierre", type=int, default=11, help="último tanteo de un solo nivel")
    parser.add_argument("--columna", type=int, nargs=2, metavar=("W", "X"))
    opciones = parser.parse_args()
    banco = genera()
    if opciones.emitir:
        emite(banco)
        return
    if opciones.columna:
        w, x = opciones.columna
        if w < 1 or not 0 < x < 3 ** w or not x % 3:
            parser.error("la columna necesita w positivo y una unidad entre 1 y 3^w-1")
        print(proyecta(w, x, banco))
        return
    if min(opciones.altura, opciones.plazo, opciones.cierre) < 0:
        parser.error("los límites deben ser no negativos")
    coteja(banco)
    print("T par x/2, impar (3x+1)/2. Cuatro ramas x+j*3^w, 0≤j≤3.")
    print(f"Relojes independientes de 0 a {opciones.plazo}. Se continúa tras 1.")
    print("Hijas tras cancelar pares. q es el mínimo que cubre el nivel completo.")
    print("w D columnas hijas_min hijas_max q primer_x_con_ese_plazo")
    for w in range(1, opciones.altura + 1):
        n, a, b, q, x = nivel(w, opciones.plazo, banco)
        print(w, 3 ** w, n, a, b, q if q <= opciones.plazo else ">" + str(opciones.plazo), x)
    print("Prueba local de suficiencia de un nivel para las instancias enumeradas.")
    print("Se supone paridad par. Se usan unidades menores que 4D y sólo flechas internas.")
    print("w D componentes_sin_1 pendientes rondas")
    for w in range(1, opciones.cierre + 1):
        print(w, 3 ** w, *cierre(3 ** w))


if __name__ == "__main__":
    main()
