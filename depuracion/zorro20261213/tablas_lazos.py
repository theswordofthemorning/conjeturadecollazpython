"""Rutas del Ratón y banda de lazos. La generación nunca cambia los certificados."""
from argparse import ArgumentParser
from pathlib import Path
from collections import deque

from caminos_una_clase import arbol, construir, generar, seguir


CARPETA = Path(__file__).resolve().parent
BUSQUEDAS = {(72, 11): (65536, 95000), (72, 59): (65536, 95000),
             (24, 19): (768, 20000)}


def unir(a, b):
    colas = [deque([(a, b)]), deque([(2*a, 2*b)])]
    rutas = [{(a, b): ""}, {(2*a, 2*b): ""}]
    while sum(map(len, rutas)) < 180000 and all(colas):
        lado = int(len(colas[0]) > len(colas[1]))
        origen = colas[lado].popleft()
        for i in range(10):
            fin = seguir(24, 19, origen, i)
            if fin is None or fin[0] > 16*384*a or fin in rutas[lado]:
                continue
            x, y = min(origen, fin)
            if i >= 6 and not (2*a <= x <= 384*a and 2*b <= y <= 384*b):
                continue
            rutas[lado][fin] = rutas[lado][origen] + str(i)
            if fin in rutas[1-lado]:
                inversa = "".join("1032548967"[int(j)] for j in reversed(rutas[1][fin]))
                return rutas[0][fin] + inversa
            colas[lado].append(fin)


def ascensos():
    pendientes = [19]
    hojas = {}
    for nivel in range(8):
        a = 24 << nivel
        abiertos = []
        for b in pendientes:
            palabra = unir(a, b)
            if palabra:
                hojas[a, b] = palabra
            else:
                abiertos.extend([b, b+a])
        pendientes = abiertos
    if pendientes:
        raise ValueError(pendientes)
    return hojas


def banda(tabla, subida):
    codigo = ["namespace BandaLazo"]
    for sube, filas in ((True, subida), (False, tabla)):
        if not sube:
            codigo.append("namespace Bajar")
        for (a, b), palabra in filas.items():
            puntos = [(a, b)]
            for i in palabra:
                paso = seguir(24, 19, puntos[-1], int(i))
                if paso is None:
                    raise ValueError(f"Arista inválida en {a}, {b}")
                puntos.append(paso)
            if sube and puntos[-1] != (2*a, 2*b):
                raise ValueError(f"Destino equivocado en {a}, {b}")
            argumentos = "" if sube else f"{puntos[-1]} "
            prueba = "" if sube else " (by decide)"
            codigo.extend([f"theorem via_{a}_{b} : Hoja {a} {b} :=",
                           f"  cert {argumentos}{puntos[1:-1]} (by decide +kernel) (by decide +kernel){prueba}"])
        if sube:
            codigo.extend(["theorem sube : Hoja 24 19 := " + arbol(subida, 24, 19),
                           "#print axioms sube"])
    codigo.extend(["theorem baja : Tabla := by", "  intro b hb hu"])
    for b in range(1, 25):
        codigo.extend([f"  by_cases e{b} : b={b}", f"  · rw [e{b}]",
                       "    exact " + arbol(tabla, 24, b)])
    return codigo + ["  omega", "#print axioms baja", "end Bajar", "end BandaLazo"]


def preparar(archivo, bandas, destino, buscar):
    tablas = {clase: {} for clase in BUSQUEDAS}
    lineas = archivo.read_text(encoding="utf-8").splitlines()
    if buscar:
        halladas = []
        for (m, r), (factor, nodos) in BUSQUEDAS.items():
            halladas.extend(construir(m, r, factor, nodos, 10))
        if halladas != lineas:
            raise ValueError("La búsqueda no reproduce los descensos")
    for fila in lineas:
        *datos, palabra = fila.split()
        m, r, a, b = map(int, datos)
        tabla = tablas[m, r]
        if (a, b) in tabla:
            raise ValueError(f"Hoja repetida en {fila}")
        tabla[a, b] = palabra
    subida = {}
    for fila in bandas.read_text(encoding="utf-8").splitlines():
        a, b, palabra = fila.split()
        clave = int(a), int(b)
        if clave in subida:
            raise ValueError(f"Hoja repetida en {fila}")
        subida[clave] = palabra
    if buscar and ascensos() != subida:
        raise ValueError("La búsqueda no reproduce los ascensos")
    salida = ["import BandaLazo", "namespace UnaClase",
              "set_option maxHeartbeats 16000000", "set_option maxRecDepth 20000"]
    for (m, r), tabla in tablas.items():
        salida.extend(generar(m, r, tabla))
    salida.extend(["end UnaClase", "set_option maxHeartbeats 16000000",
                   "set_option maxRecDepth 20000"])
    salida.extend(banda(tablas[24, 19], subida))
    destino.write_text("\n".join(salida + [""]), encoding="utf-8")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--archivo", type=Path, default=CARPETA / "caminos_lazos_20261217.txt")
    parser.add_argument("--bandas", type=Path, default=CARPETA / "bandas_lazos_20261217.txt")
    parser.add_argument("--destino", type=Path, required=True)
    parser.add_argument("--buscar", action="store_true", help="Repetir la búsqueda de descensos y ascensos")
    args = parser.parse_args()
    preparar(args.archivo, args.bandas, args.destino, args.buscar)
