"""Control pequeño del artículo. Python 3.10 o posterior, sin bibliotecas externas.

Los datos son ejemplos ya publicados en el cuaderno o guardados en el
laboratorio. No importa programas antiguos, no toca SQLite y no pone en
marcha exploraciones de nuevos parámetros.
"""
from argparse import ArgumentParser


def exigir(condicion, detalle):
    if not condicion:
        raise ValueError(detalle)


def atajo(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def salida(x, pasos):
    peso = 0
    for _ in range(pasos):
        peso += x % 2
        x = atajo(x)
    return x, peso


def recta(a, b, pasos):
    """Imagen de a+b*t en la rama de paridades fijada por a, incluido t=0."""
    exigir(b % (1 << pasos) == 0, ("traslación", a, b, pasos))
    z, w = salida(a, pasos)
    return z, (b >> pasos) * 3 ** w


def comprobar_portada():
    for fila in [(14, 7, 11, 17, 26, 13, 20), (15, 23, 35, 53, 80, 40, 20)]:
        exigir(all(atajo(x) == y for x, y in zip(fila, fila[1:])), fila)
    palabra = "AABAAABBAAAAAABAAAAABABAAABAAABBB".replace("A", "1").replace("B", "110")
    exigir(len(palabra) == 53, palabra)
    x = 6416623
    for bit in palabra:
        exigir(x % 2 == int(bit), ("palabra", x, bit))
        x = atajo(x)
    exigir(salida(23, 3)[0] == 80 and palabra[3] == "1", 23)
    exigir(3 ** 100 < 2 ** 159 and 3 ** 5 < 2 ** 8, "cotas de Perdices")
    exigir(12079 * 665 - 7621 * 1054 == 1, "determinante")
    print("Portada, palabra de octubre y cotas aritméticas comprobadas.")


def comprobar_raton():
    totales = [0] * 6
    for r in range(1, 97):
        x = 97 if r == 1 else r
        if x % 2 == 0:
            grupo, y, b, i, j = 0, x // 2, 48, 1, 0
        elif x % 4 == 1:
            grupo, y, b, i, j = 1, (3 * x + 1) // 4, 72, 2, 0
        elif x % 16 == 3:
            grupo, y, b, i, j = 2, (9 * x + 5) // 16, 54, 4, 0
        elif x % 32 == 23:
            grupo, y, b, i, j = 3, 16 * (x // 32) + 11, 48, 5, 4
        elif x % 3 == 2:
            grupo, y, b, i, j = 4, (2 * x - 1) // 3, 64, 0, 1
        else:
            totales[5] += 1
            continue
        exigir(0 < y < x and 0 < b <= 96, ("orden", r))
        exigir(recta(x, 96, i) == recta(y, b, j), ("Ratón", r))
        totales[grupo] += 1
    exigir(totales == [48, 24, 6, 3, 5, 10], totales)
    filas = [(39423, 35522, 35521, 59049, 0),
             (52223, 47055, 27883, 34992, 4),
             (59135, 53283, 35521, 39366, 1)]
    for r, a, l, b, i in filas:
        exigir(0 < l < r and 0 < b < 65536, ("orden", r))
        exigir(recta(r, 65536, 16) == (3 * a - 1, 3 * 59049), ("centro", r))
        exigir(recta(l, b, i) == (a - 1, 59049), ("izquierda", r))
        exigir(recta((r - 3) // 4, 16384, 14) == (9 * a - 1, 9 * 59049), ("derecha", r))
    print("Las 96 filas y las tres identidades de Quince menos concuerdan.")


def comprobar_columna():
    d, i = 70, 11767897353
    ramas = [8 + 18 * (i + p * (1 << d)) for p in range(4)]
    citas = [(0, 2, 3, 75, 158866614272), (1, 74, 2, 75, 35303692061)]
    for p, j, q, k, z in citas:
        exigir(salida(ramas[p], j)[0] == salida(ramas[q], k)[0] == z, (p, q, z))
    print("Las dos citas de R807 concuerdan.")


def techo(a, b):
    return -((-a) // b)


def borde(largo):
    c = 1
    for i in range(largo + 1):
        a = 1 << i
        for j in range(largo + 1):
            b = 3 ** j
            if a != b:
                c = max(c, techo(min(a, b), abs(a - b)))
    return largo * c // 3


def ausencia(x, d, u):
    """Excluye una visita de un menor hasta H para un representante x.

    Proposición 6. Si hubiera una llegada de reloj mínimo l y peso p,
    la corrección en unidades de origen sería <= p/3. Se revisan todos
    los enteros de los intervalos, incluso cuando se repiten.
    """
    h = d + (3 ** u).bit_length() - 1
    exigir(x > borde(h + 1), ("borde", x, h))
    z = x
    for _ in range(d):
        z = atajo(z)
        exigir(z >= x, ("descenso", x))
    cantidad = 0
    for l in range(1, h + 1):
        a = (1 << l) * z
        for p in range(1, l + 1):
            g = 3 ** p
            izquierda = max(techo(2 * x - 1, 3), techo(3 * a - p * g, 3 * g))
            derecha = min(x - 1, a // g)
            for y in range(izquierda, derecha + 1):
                cantidad += 1
                exigir(salida(y, l)[0] != z, ("visita", x, l, p, y))
    return h, cantidad


def comprobar_reglas():
    # Casos P262143 de plantillas.jsonl.gz y cinco.jsonl.gz, 2026-12-24-b1.
    tres = [(0, 3, 85, 198472861284888157003851525787),
            (1, 3, 85, 621023061360964624169419260911),
            (2, 3, 85, 1043573261437041091334986996039)]
    cinco = [(0, 9, 169, 2718782946159606665283325150147557444168878745953733231),
             (1, 3, 167, 4082414597440890143440289898811080327951644555710102831),
             (2, 3, 167, 6125741985262075287918085935011492572776630051954905727),
             (3, 9, 169, 10892092497444347243194509294949206423468820730932944831),
             (6, 9, 169, 19065402048729087821105693439750855402768762715912156443)]
    for b, t, filas, u in [(50, 337198438675955042420004, tres, 52),
                            (102, 4628772389693589864072508162351564463055015115351,
                             cinco, 105)]:
        x = 262143 + 589824 * t
        m = 589824 * 3 ** b
        exigir(0 <= t < 3 ** b and m == 2 ** 16 * 3 ** (b + 2), ("familia", b))
        for j, paso, k, y in filas:
            incremento = 2 ** (k + 15)
            exigir(0 < y < x + j * m and incremento <= paso * m, ("orden", j))
            exigir(recta(y, incremento, k) == recta(x + j * m, paso * m, 1), (b, j))
        for q in range(9):
            retrasos = [k-1 for j, paso, k, _ in filas if q % paso == j]
            esperado = 84 if b == 50 else (168 if q % 3 == 0 else 166)
            exigir(retrasos == [esperado], (b, q, retrasos))
        # e=0 en el segundo ejemplo. El mismo x representa al hijo excepcional.
        h, cantidad = ausencia(x, 16, u)
        exigir(h == (98 if b == 50 else 182), ("reloj", b, h))
        print(f"Padre 262143, {b} tritos, {len(filas)} reglas. "
              f"Ausencia hasta {h} inclusivo, {cantidad} candidatos con multiplicidad.")


def principal():
    argumentos = ArgumentParser(description=__doc__)
    argumentos.add_argument("--caso", choices=("todos", "portada", "raton", "columna", "reglas"),
                            default="todos")
    caso = argumentos.parse_args().caso
    for nombre, verificar in [("portada", comprobar_portada), ("raton", comprobar_raton),
                              ("columna", comprobar_columna), ("reglas", comprobar_reglas)]:
        if caso in ("todos", nombre):
            verificar()
    print("Control local de ejemplos. No valida los censos ni prueba Collatz.")


if __name__ == "__main__":
    principal()
