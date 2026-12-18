"""Cotejo de ejemplos para elegir ruta. No modifica la base ni los censos."""
import argparse
from pathlib import Path
from tarfile import open as abrir_paquete

from control_derechas import elegido
from control_fuente_entrante import clases
from control_primer_codigo import marca, primero
from control_regreso_total import exigir, hojas, paso


def origen(v):
    k = v // 2
    return 81*k+20 if v % 2 else 9*k+2


def comprobar_relevo(t):
    p = 9143 + 2**37*t
    q = 15429 + 27*2**33*t
    k = 5567 + 8*3**21*t
    u, w, v = 2*k, 2*p+1, 2*q+1
    exigir(u < w < v and all(map(elegido, (u, w, v))), (t, u, w, v))
    x = origen(w)
    for _ in range(4):
        x = paso(x)
    exigir(x == origen(v), (t, x))
    for d in range(1, 31):
        x = paso(x)
        if d == 17:
            exigir(x == 563033 + 2**16*3**17*t, (t, d, x))
            s = 6*k+1
            exigir(s in hojas(x) & hojas(origen(u)) and marca(s) == u, (t, s))
    exigir(x == origen(u) < origen(w), (t, x))


def comprobar_visita(p, q, d, w):
    a, Q, sirve = clases(p)
    exigir(q < p and elegido(2*q+1) and not sirve, (p, q))
    l = (Q-1)//3
    exigir(a == 0 and Q % 27 == 25 and l > p and l % 9 != 2, (p, l))
    x = origen(2*q+1)
    peso = 0
    for i in range(d):
        if i == d-1:
            exigir(x == 9*l+2 == 48*p+11, (p, l, x))
        peso += x % 2
        x = paso(x)
    exigir((peso, x) == (w, 72*p+17), (p, q, peso, x))
    y = origen(2*p+1)
    exigir((3*x+1)//4 == (2*y-1)//3 == 54*p+13, (x, y))
    exigir(hojas(x) & hojas(y) and paso(paso(paso(x))) == y, (x, y))


def comprobar_borde():
    exigir(list(filter(elegido, range(7))) == [0, 2], 7)
    for v in (0, 2, 7):
        x = origen(v)
        for i in range(46):
            if v < 7:
                exigir(x != 263, (v, i))
            if (v, i) in ((2, 4), (7, 45)):
                exigir(x == 20, (v, i, x))
            if v < 7 and i == 10:
                exigir(x in (1, 2), (v, x))
            x = paso(x)
    exigir(paso(1) == 2 and paso(2) == 1, "ciclo")


def componente(limite, plazo, codigo):
    # Reconstruir la incidencia lado-hoja sin usar los mínimos del paquete.
    por_hoja = {}
    por_lado = []
    for v in range(2*limite):
        x = origen(v)
        etiquetas = set()
        for _ in range(plazo+1):
            etiquetas.update(hojas(x))
            x = paso(x)
        por_lado.append(etiquetas)
        for s in etiquetas:
            por_hoja.setdefault(s, set()).add(v)
    vistos = {codigo}
    cola = [codigo]
    while cola:
        for s in por_lado[cola.pop()]:
            for v in por_hoja.pop(s, ()):
                if v not in vistos:
                    cola.append(v)
                    vistos.add(v)
    return sorted(vistos)


def leer_cortes(paquete, alturas):
    nombres = {nombre for h in alturas for nombre in (
        f"base{h}", f"plazo{h}", f"p{h}.raices", f"grupos{h}")}
    tablas = {}
    with abrir_paquete(paquete, "r|xz") as datos:
        for entrada in datos:
            nombre = Path(entrada.name).name
            if nombre not in nombres:
                continue
            with datos.extractfile(entrada) as archivo:
                tablas[nombre] = [tuple(map(int, linea.split())) for linea in archivo]
            nombres.remove(nombre)
            if not nombres:
                break
    exigir(not nombres, nombres)
    return tablas


def contrastar(tablas):
    raiz, = (s for s, w, *_ in tablas["base13"] if w == 18287)
    lados = sorted(v for v, s, _ in tablas["grupos13"] if s == raiz)
    exigir(lados == [18287, 30859], lados)
    propio = primero(18287, 40)
    exigir(propio["H"] == 21, propio)
    print("H=15", lados, "hoja menor por relevo en 17, primera propia en", propio["H"])

    filas = [fila for fila in tablas["base13"] if fila[1] == 29707]
    exigir(len(filas) == 1, filas)
    grupo = componente(2**14, 15, 29707)
    exigir(filas[0][1:4] == (min(filter(elegido, grupo)), min(grupo), len(grupo)), grupo)
    exigir(grupo == [21149, 29707] and not elegido(21149), grupo)
    print("H=15", grupo, "mínimo elegido", min(filter(elegido, grupo)))
    grupo = componente(2**14, 16, 29707)
    exigir(grupo == [21149, 29307, 29707] and elegido(29307), grupo)
    print("H=16", grupo, "mínimo elegido", min(filter(elegido, grupo)))
    propio = primero(29707, 64)
    exigir((propio["fisico"], propio["H"]) == (2, 42), propio)
    print("Primera caída de valor", propio["fisico"], "primera hoja propia menor", propio["H"])


def comparar(tablas, h):
    L, H = 2 << h, 6*h//5
    base = {s: w for s, w, *_ in tablas[f"base{h}"]}
    cinco = {s: w for s, w, *_ in tablas[f"plazo{h}"]}
    destino = dict(tablas[f"p{h}.raices"])
    exigir(base.keys() == destino.keys(), h)
    nuevos = {w for w in base.values() if L <= w < 2*L}
    derechos = {w for w in nuevos if w % 2}
    bajan = {w for s, w in base.items() if w in nuevos and 0 <= cinco[destino[s]] < w}

    # El tercer campo de grupos es T^(H+1) del lado, fuera de la base inicial.
    solo, grupo, visitas = set(), set(), set()
    for v, s, x in tablas[f"grupos{h}"]:
        w = base[s]
        for _ in range(5):
            if w in nuevos and any(marca(t) < w for t in hojas(x)):
                grupo.add(w)
                if v == w:
                    solo.add(w)
            if v % 2 and elegido(v) and x % 72 == 17:
                receptor = 2*(x//72)+1
                if receptor in derechos and v < receptor:
                    visitas.add(receptor)
            x = paso(x)

    # Segundo cómputo desde todos los visitantes derechos elegidos, incluso en la base.
    directas = set()
    for q in range(L):
        if q % 8 not in (3, 5, 7):
            continue
        x = 81*q+20
        for d in range(1, H+6):
            x = paso(x)
            p, r = divmod(x, 72)
            if r == 17 and q < p and 2*p+1 in derechos:
                exigir(d > H, (h, p, q, d))
                directas.add(2*p+1)
    exigir(visitas == directas and grupo | visitas <= bajan, h)
    if h == 13:
        exigir(18287 in grupo - solo, h)
    # La columna directo del calendario anterior incluye también los mínimos izquierdos.
    ruta = Path(__file__).with_name("ventana_exacta_20261216.txt")
    lineas = ruta.read_text(encoding="utf-8").splitlines()
    fila = next(linea for linea in lineas if linea.startswith(f"{h} "))
    anterior = dict(zip(lineas[0].split(), map(int, fila.split()), strict=True))
    exigir(anterior["minimos"] == len(nuevos) and anterior["baja"] == len(bajan), h)
    exigir(anterior["directo"] == len(grupo), h)
    total = bajan & derechos
    return tuple(map(len, (derechos, total, visitas, solo & derechos, grupo & derechos,
                           grupo & visitas, total - grupo - visitas)))


def principal():
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--paquete", required=True, type=Path)
    opciones.add_argument("--alturas", type=int, nargs="+", choices=range(13, 19), required=True)
    args = opciones.parse_args()
    alturas = sorted(set(args.alturas))
    comprobar_borde()
    for t in [*range(8), 10**20]:
        comprobar_relevo(t)
    for p, q, d, w in ((192, 101, 4, 3), (14853, 14653, 16, 10)):
        for t in [*range(8), 10**20]:
            comprobar_visita(p + 3**(w+2)*t, q + 2**(d+3)*t, d, w)
        print("Visitas comprobadas para p inicial", p, "en fechas", d, "y", d+3)
    tablas = leer_cortes(args.paquete, alturas)
    if 13 in alturas:
        contrastar(tablas)
    print("h derechos bajan visitas propio grupo ambos restantes")
    filas = []
    for h in alturas:
        filas.append(comparar(tablas, h))
        print(h, *filas[-1])
    print("Total", *map(sum, zip(*filas)))


if __name__ == "__main__":
    principal()
