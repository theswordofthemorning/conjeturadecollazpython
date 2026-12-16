"""Control de los visitantes de x en tres pasos y de las tres clases a 6h/5."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from control_aisladas import sin_visitante
from control_coste_acceso import preimagenes
from control_fechas_grafo import prefijo
from criba_izquierda import clase


def ultimo(z, i):
    return list(prefijo(z, i))[-1]


def filas():
    # Calcular las pendientes por diferencias en dos índices sucesivos.
    for j in range(4):
        q = 2**j
        for s in range(q):
            for m, c in [(9, 2), (81, 20)]:
                b = ultimo(m*s+c, j)
                a = ultimo(m*(s+q)+c, j)-b
                assert 0 < b < a and (81*27) % a == 0
                yield q, s, a, b


def generar(salida):
    # Una sola fila válida en toda la rama basta para cortar. El barrido
    # C++ verifica por preimágenes todas las ramas conservadas y cortadas.
    tabla = list(filas())
    assert len(tabla) == 30
    hojas = [0]
    for i in range(21):
        m = 2**i
        siguientes = []
        for r in hojas:
            b = ultimo(9*r+2, i)
            a = ultimo(9*(r+m)+2, i)-b
            t = int(r == 0)
            for q, s, u, v in tabla:
                if a % u or b % u != v:
                    continue
                if q*(a//u) <= m and q*((a*t+b)//u)+s < m*t+r:
                    break
            else:
                siguientes.append(r)
        hojas = siguientes if i == 20 else siguientes+[r+m for r in siguientes]
    assert len(hojas) == len(set(hojas)) == 5227
    assert sum(r % 16 == 14 for r in hojas) == 5
    cuenta = Counter(clase(r) for r in hojas)
    print('restos por clase', sorted(cuenta.items()))
    candidatos = 19*sum(cuenta[c] for c in [(6, 21), (9, 303), (6, 63)])
    assert candidatos == 96178
    print('candidatos por período', candidatos)
    salida.write_text(''.join(f'{r}\n' for r in hojas))
    print('restos', len(hojas), 'especiales', [r for r in hojas if r % 16 == 14])
    print('sha256', sha256(salida.read_bytes()).hexdigest())


def fecha(k, sitios, J):
    x, y = 9*k+2, 81*k+20
    nivel = set(sitios)
    vistos = set()
    for j in range(J+1):
        hijos = set()
        for z in nivel:
            if (z < x and z % 9 == 2) or (z < y and z % 81 == 20):
                return j
            if j < J and z % 3 and (z+1)*2**(J-j) <= (y+1)*3**(J-j):
                hijos.update(preimagenes(z))
        vistos.update(nivel)
        nivel = hijos-vistos
    return J+1


def cruce(anteriores, simultanea, salida):
    # Condición fija de entrada. Todos los índices evitaban el contacto
    # con j=0 en los primeros veinte pasos del extremo izquierdo.
    grupo = [2**20+int(r) for r in anteriores.read_text().splitlines()]
    grupo = [k for k in grupo if k % 9 != 2]
    assert len(set(grupo)) == len(grupo) == 4789
    print('simultánea', sha256(simultanea.read_bytes()).hexdigest())
    pendientes = {int(k) for k, a, b, d in (r.split() for r in
                  simultanea.read_text().splitlines()) if int(a)}
    fechas = []
    faltan = set()
    resueltos = []
    for k in grupo:
        x = 9*k+2
        p = list(prefijo(x, 24))
        i, j = fecha(k, p[:21], 24), fecha(k, p, 24)
        assert 0 <= j <= i <= 25 and i > 0
        fechas.append((i, j))
        if j > 24:
            faltan.add(k)
            assert 12*(min(p)+1) > x
            if k not in pendientes:
                q = set(prefijo(9*x+2, 24))
                assert not q.isdisjoint(p)
                assert 12*(min(q)+1) <= x or not sin_visitante(k, q, 24)
                resueltos.append(k)
    assert len(pendientes) == 880 and pendientes <= faltan and len(faltan) == 883
    print('sin contacto a 24', sorted(Counter(clase(k) for k in faltan).items()))
    print('con reunión y apoyo derecho', sorted(resueltos))
    print('J sin_contacto_H20 sin_contacto_H24')
    with salida.open('w') as archivo:
        for J in range(25):
            a = sum(i > J for i, j in fechas)
            b = sum(j > J for i, j in fechas)
            fila = dict(serie='visitante_tres', fecha='2026-12-16', indice=20,
                        plazo=J, total=len(grupo), formula=a, copa=b, ambas=b)
            print(json.dumps(fila, separators=(',', ':')), file=archivo)
            print(J, a, b)


def bordes():
    # Para cada h<35 resolver directamente 27k+19 ≡ 0 módulo 2^(H-1).
    # Es la condición n>=H-6 en la clase de 4247.
    casos = []
    for h in range(20, 35):
        H = 6*h//5
        m = 2**(H-1)
        r = (-19*pow(27, -1, m)) % m
        for k in range(2**h+(r-2**h) % m, 2**(h+1), m):
            assert k % 16384 == 4247
            casos.append(k)
            print('borde', h, H, k)
    assert casos == [6213783, 39768215]
    for k, i, l, j, m, c in [(6213783, 0, 2182069, 8, 81, 20),
                            (39768215, 32, 5592405, 26, 9, 2),
                            (27962026, 26, 13981013, 25, 9, 2)]:
        z = ultimo(9*k+2, i)
        assert l < k and z == ultimo(m*l+c, j)
        print('contacto k i visitante j sitio', k, i, m*l+c, j, z)
    for a, pasos in [(9*39768215+2, 287), (81*39768215+20, 306)]:
        camino = list(prefijo(a, pasos))
        assert camino.index(1) == pasos
        print('primera llegada a 1', a, pasos)
    for k, H in [(1048917, 24), (1055023, 24), (1097087, 24),
                 (39768215, 31), (27962026, 25)]:
        x = 9*k+2
        p, q = (set(prefijo(b, H)) for b in (x, 9*x+2))
        assert 12*(min(p | q)+1) > x and p.isdisjoint(q)
        assert sin_visitante(k, p | q, H)
        print('doble sin reunión k H clase', k, H, *clase(k))


def main():
    p = ArgumentParser(description=__doc__)
    modo = p.add_mutually_exclusive_group(required=True)
    modo.add_argument('--generar', type=Path)
    modo.add_argument('--cruce', type=Path, nargs=3, metavar=('anteriores', 'simultanea', 'salida'))
    modo.add_argument('--bordes', action='store_true')
    opciones = p.parse_args()
    if opciones.generar:
        generar(opciones.generar)
    elif opciones.cruce:
        cruce(*opciones.cruce)
    else:
        bordes()


if __name__ == '__main__':
    main()
