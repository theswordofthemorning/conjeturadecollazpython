"""Visitantes dentro de cada familia. Pruebas exactas de VENTANA_FAMILIAS.md."""

import argparse
from collections import Counter

from cotejar_tres_unos import caminar, paso
from mapa_familias import visitantes


def ruta(n, tope):
    """Cerrar la órbita incluyendo el ciclo del uno. Fallar si falta un certificado."""
    sitios = {}
    for i in range(tope+1):
        if n in sitios:
            assert n in (1, 2) and 1 in sitios and 2 in sitios
            return sitios
        sitios[n] = i
        n = paso(n)
    raise ValueError(f"Faltó completar la órbita con {tope} pasos")


def primero(trayecto, previos):
    for y, i in trayecto.items():
        if y in previos:
            m, j = previos[y]
            return i, m, j, y
    raise ValueError("No hubo encuentro en las órbitas cerradas")


def estudiar(r, X, h, tope):
    """Clasificar cada sitio por el menor origen de la fila que lo alcanza."""
    previos = {}
    ultima = {}
    fallos = [0, 0]
    enlaces = {}
    for n in range(r, X+1, 96):
        trayecto = ruta(n, tope)
        if ultima:
            enlace = primero(trayecto, previos)
            vecino = primero(trayecto, ultima)
            assert enlace[0] <= vecino[0]
            enlaces[n] = enlace
            fallos[0] += int(enlace[0] > h)
            fallos[1] += int(vecino[0] > h)
        ultima = {y: (n, i) for y, i in trayecto.items()}
        for y, dato in ultima.items():
            previos.setdefault(y, dato)
    return previos, enlaces, fallos


def reconstruir(r, X, h, tope, y):
    """Otra cuenta. Orden descendente y paridades mediante el paso clásico."""
    pendientes = {}
    extremo = None
    vecino = 0
    siguiente = set()
    for n in range(X-(X-r) % 96, r-1, -96):
        valor = n
        nuevos = {}
        for j in range(tope+1):
            if valor in nuevos:
                assert 1 in nuevos
                break
            nuevos[valor] = j
            if valor & 1:
                valor = 3*valor+1
            valor >>= 1
        else:
            raise ValueError(f"Sin cierre desde {n}")
        if y in nuevos:
            extremo = n, nuevos[y]
        for z in nuevos:
            pendientes.pop(z, None)
        if siguiente:
            vecino += int(siguiente.isdisjoint(nuevos))
        siguiente = {z for z, i in nuevos.items() if i <= h}
        if n != r:
            for z in siguiente:
                pendientes[z] = n
    # Un origen puede perder parte de su prefijo pero conservar sitios anteriores.
    # Sólo importa el último, pues una reunión persiste.
    precandidatos = set(pendientes.values())
    sin_visita = 0
    for n in precandidatos:
        if pendientes.get(caminar(n, h)[0]) == n:
            sin_visita += 1
    return extremo, [sin_visita, vecino]


def ejemplo(tope):
    anterior = {}
    for n in range(1, 7227):
        y = n
        for j in range(tope+1):
            if y in anterior:
                break
            anterior[y] = n, j
            y = paso(y)
        else:
            raise ValueError(f"Tramo incompleto desde {n}")
    x = ruta(7227, tope)
    for titulo, indices, esperado in (
        ("vecino", [7131], (80, 7131, 118, 20)),
        ("misma familia", range(27, 7227, 96), (52, 4635, 26, 8930)),
        ("todos los menores", [], (4, 703, 26, 12197)),
    ):
        tabla = {}
        for n in indices:
            for y, i in ruta(n, tope).items():
                tabla.setdefault(y, (n, i))
        resultado = primero(x, tabla or anterior)
        assert resultado == esperado
        print(f"7227, {titulo}, (i,m,j,sitio)={resultado}")


def recuento(X, h, tope, y):
    total = Counter()
    filas = []
    cortos = visitantes(y, 35)
    assert len(cortos) == 96
    print("r n t_hasta_y primer_i menor j encuentro directo_j directo_m pendientes_internos pendientes_vecino")
    for r in range(1, 97):
        previos, enlaces, fallos = estudiar(r, X, h, tope)
        extremo, otra = reconstruir(r, X, h, tope, y)
        assert otra == fallos, (r, otra, fallos)
        assert y in previos and extremo == previos[y]
        n, t = extremo
        i, m, j, z = enlaces[n]
        assert t < i and m < n and m % 96 == n % 96 == r % 96
        assert caminar(n, t)[0] == y and caminar(n, i)[0] == caminar(m, j)[0] == z
        d, a = cortos[r]
        assert caminar(a, d)[0] == y and a % 96 == r % 96
        filas.append((n, t, i, d))
        print(r, n, t, i, m, j, z, d, a, *fallos)
        total.update({"orígenes": len(enlaces), "interna": fallos[0], "vecino": fallos[1]})
    print(f"X={X}, h={h}, sitio y={y}, se omiten las 96 cabeceras")
    print(dict(total))
    for nombre, lista in zip(("mínimo por fila", "pasos del mínimo", "primer encuentro interno", "pasos más cortos"), zip(*filas)):
        print(f"{nombre} entre {min(lista)} y {max(lista)}")


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--hasta", type=int, required=True)
    argumentos.add_argument("--plazo", type=int, required=True)
    argumentos.add_argument("--tope", type=int, required=True)
    opciones = argumentos.parse_args()
    if not __debug__ or opciones.hasta < 45024 or min(opciones.plazo, opciones.tope) < 1:
        raise ValueError("Requiere aserciones, X≥45024 y plazos positivos")
    ejemplo(opciones.tope)
    recuento(opciones.hasta, opciones.plazo, opciones.tope, 17860)


if __name__ == "__main__":
    ejecutar()
