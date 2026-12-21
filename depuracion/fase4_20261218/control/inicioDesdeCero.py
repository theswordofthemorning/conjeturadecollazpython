"""Fijar el aviso anterior a 16 y aprovechar certificados de los mínimos.

Se generan consultas a las dos tablas de continuaciones de F4-218.
Se comprueba el cruce con la unión de F4-222 antes de descontar.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from csv import DictReader, writer
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from leerVisitas import camino, columna, paso

M = 3**10
H = 389
J = 68
LARGA = 65535


def leer(ruta):
    with ruta.open(encoding='utf-8') as f:
        return [{k: int(v) for k, v in fila.items()} for fila in DictReader(f)]


def escribir(ruta, cabecera, datos):
    with ruta.open('w', encoding='utf-8', newline='') as archivo:
        tabla = writer(archivo, lineterminator='\n')
        tabla.writerow(cabecera.split())
        tabla.writerows(datos)


def aviso(x):
    # Si la racha que contiene la posición 15 ya terminó se mantiene
    # sólo la prohibición de un cero inmediato. Un aviso anterior a
    # otra racha ya resuelta no se usa.
    z, w, f, creador = x, 0, 0, -1
    for j in range(16):
        if z % 2:
            assert z > 1
            if f == 3:
                f, creador = 0, -1
            directo = z < 2*x+1 and 3**w < 2**(j+1)
            impar = (w > 0 and z > 2 and z % 3 == 2 and z < 3*x+2
                     and 3**w < 3*2**j)
            if f == 0 and (directo or impar):
                f, creador = 1, j
        else:
            assert f != 3
            f = 3 if f else 0
        w += z % 2
        z = paso(z)
    return f, creador, w, z % M


def es_entrada(x):
    # Contraste a partir de la última racha, sin mantener un modo.
    ruta, pesos = camino(x, 16)
    n = 16-int(ruta[15] % 2 == 0)
    k = n
    while k and ruta[k-1] % 2:
        k -= 1
    for j in range(k, n):
        y = ruta[j]//2
        escala = 2**(15-j)*3**pesos[j]
        if 0 < y < x and escala <= 65536:
            return 1 if n == 16 else 3
        if y % 3 == 2 and escala % 3 == 0:
            if 0 < (2*y-1)//3 < x and 2*escala//3 <= 65536:
                return 1 if n == 16 else 3
    return 0


class Consulta:
    def __init__(self, args):
        self.tabla = []
        self.pedidos = set()
        self.sumas = {}
        with args.inversas.open(encoding='utf-8') as f:
            assert int(next(f)) == 10
            next(f)
            for l in f:
                p, d, u, e, v, h = map(int, l.split())
                self.tabla.append((p, d, u, e, v, h))
        assert len(self.tabla) == M
        if args.respuestas:
            for l in args.respuestas.read_text(encoding='utf-8').splitlines():
                j, w, z, f, valor = map(int, l.split())
                assert 0 <= valor <= 2**(H-j)
                self.sumas[j, w, z, f] = valor

    def cuenta(self, j, w, z, f):
        if f < 0:
            return 0
        clave = j, min(258, w), z % M, f
        assert 16 <= j <= H and w > j*4961//7863 and z % 3
        self.pedidos.add(clave)
        return self.sumas[clave] if self.sumas else 0

    def prefijo(self, x, j, modo):
        ruta, pesos = camino(x, j)
        m, pide = modo, False
        for l in range(16, j):
            z, w = ruta[l], pesos[l]
            p, d, u, e, v, h = self.tabla[z % M]
            if (3**w << d) < (3**p << l):
                return 0
            exige = pide or w <= 4961*l//7863+1
            pide = exige and z % 3 == 2
            if z % 2:
                if m == 4 or (3**(w+1) << e) < (3**u << l):
                    return 0
                if m == 3:
                    m = 0
                i, g = self.tabla[(z//2) % M][:2]
                if (3**w << g) < (3**i << (l+1)):
                    m |= 1
                if (3**(w+1) << h) < (3**v << l):
                    m |= 2
                if m == 3:
                    return 0
            else:
                if m == 3 or (exige and not pide) or w <= 4961*(l+1)//7863:
                    return 0
                m = m+2 if m in (1, 2) else 0
        return self.cuenta(j, pesos[j], ruta[j], 2*m+int(pide))

    def larga(self):
        # Son las dos únicas posibilidades que a 68 todavía no han
        # terminado el primer par de bits que comienza en un cero.
        a = (3**67-1)//2
        return (self.cuenta(68, 67, a, 0)-self.cuenta(68, 67, a, 6)
                + self.cuenta(68, 68, M-1, 0)-self.cuenta(68, 68, M-1, 2))


def semilla(a, sufijo):
    j, d, p, y = (a[k+sufijo] for k in ('j', 'd', 'p', 'y'))
    x = a['padre']+589824*a['t']
    w = camino(x, j)[1][-1]
    k, b = max(16, j), max(0, p-w-2)
    assert (sufijo == '14' or p <= w) and b <= int(sufijo)
    salto = 2**k if not b else 2**k*3**(2+b)
    factor = (2**(d+k-j)*3**w*salto)//(2**k*3**p)
    assert factor*2**j*3**p == salto*2**d*3**w and 0 < factor <= salto
    q, u = divmod(x, salto)
    v = y-q*factor
    assert 0 < v < u and (camino(v, d)[0][-1], camino(v, d)[1][-1]) == (camino(u, j)[0][-1], p)
    return j, d, w, p, u, v, salto, factor


def ejecutar(args):
    consulta = Consulta(args)
    e = args.evidencia
    previas = leer(e/'unionVueltas.csv')
    alturas = {v['binario']: v['restantes'] for v in leer(e/'extremosAltura.csv')}
    pares = {v['binario']: v['nuevas'] for v in leer(e/'saldo34.csv')}
    antes = {x: u-pares.get(x, 0) for x, u in alturas.items()}
    antes[LARGA] -= sum(v['ganadas'] for v in leer(e/'vueltas49.csv'))
    clases = {x: aviso(x) for x in alturas}
    assert len(clases) == 1360
    entradas = Counter()
    for x, (m, j, w, z) in clases.items():
        assert x > 1 and m == es_entrada(x)
        entradas[m] += 1
        if not m:
            assert j == -1
        if x != LARGA:
            n = consulta.cuenta(16, w, z, 0)
            if args.respuestas:
                assert n == alturas[x]
    assert entradas == {0: 998, 1: 293, 3: 69}
    iguales = defaultdict(list)
    with args.pares.open(encoding='utf-8') as f:
        for l in f:
            x, y = map(int, l.split())
            assert y < x < 2**34
            if x % 65536 != LARGA:
                iguales[x % 65536].append(x)
    excluidas = {}
    ahora = {}
    for x, (m, j, w, z) in clases.items():
        if x == LARGA:
            ahora[x] = antes[x]-consulta.larga()
            continue
        if not m:
            ahora[x] = antes[x]
            continue
        a = consulta.cuenta(16, w, z, 2*m)
        excluidas[x] = sum(consulta.prefijo(u, 34, m) for u in iguales[x])
        ahora[x] = a-excluidas[x]
    semillas = defaultdict(set)
    visitas = leer(e/'visitas49.csv')
    extras = {}
    socios = []
    for a in visitas:
        r, t = a['padre'], a['t']
        x = r % 65536
        if a['nueva0']:
            datos = semilla(a, '0')
            socios.append((r, t, 0, *datos))
            j = datos[0]
            u = datos[4]
            assert x != LARGA and u % 65536 == x and j >= 16
            if j < 34:
                assert consulta.prefijo(u, j, clases[x][0]) == 0
                continue
            assert u % 2**34 not in iguales[x]
            semillas[x].add((j, u))
        if a['nueva14'] and a['j14'] != a['j0']:
            datos = semilla(a, '14')
            b = datos[3]-datos[2]-2
            assert x != LARGA and b > 0
            socios.append((r, t, b, *datos))
            extras[r] = datos[0], b, t
    marcadas = defaultdict(list)
    netas = ahora.copy()
    for x, grupo in semillas.items():
        for j, u in sorted(grupo):
            if any(u % 2**i == v for i, v, _ in marcadas[x]):
                continue
            a = consulta.prefijo(u, j, clases[x][0])
            netas[x] -= a
            marcadas[x].append((j, u, a))
    mixtas = {}
    for r, (j, b, t) in extras.items():
        x = r % 65536
        if j <= 16:
            n = netas[x]
        else:
            assert j < 34
            u = (r+589824*t) % 2**j
            m = clases[x][0]
            n = consulta.prefijo(u, j, m)
            n -= sum(consulta.prefijo(y, 34, m) for y in iguales[x] if y % 2**j == u)
            n -= sum(c for _, y, c in marcadas[x] if y % 2**j == u)
        assert not args.respuestas or 0 <= n <= netas[x]
        # Contar las clases ternarias de cada nivel que aún competían.
        a = max(12, b)
        libres = sum(not columna(r, t % 3**b+3**b*i, 0, 12)
                     for i in range(3**(a-b)))
        assert libres > 0
        mixtas[r] = n, b, libres, a
    if not args.respuestas:
        with args.pedidos.open('w', encoding='utf-8') as f:
            for clave in sorted(consulta.pedidos, reverse=True):
                print(*clave, file=f)
        print('Consultas, avisos, semillas', len(consulta.pedidos), entradas, len(socios))
        return
    assert set(consulta.sumas) == consulta.pedidos
    assert all(0 < netas[x] <= ahora[x] <= antes[x] for x in antes)
    print('Cabeceras con ganancia por aviso, por semillas y en total',
          sum(ahora[x] < antes[x] for x in antes),
          sum(netas[x] < ahora[x] for x in antes),
          sum(netas[x] < antes[x] for x in antes))
    print('Cabeceras con semillas distintas', len(semillas), 'columnas', len(mixtas))
    escribir(args.salida/'avisos.csv', 'binario modo emision peso resto anterior por_aviso por_visita nuevas_abiertas',
             ((x, *clases[x], antes[x], antes[x]-ahora[x], ahora[x]-netas[x], netas[x])
              for x in sorted(clases)))
    escribir(args.salida/'sociosMinimos.csv', 'padre t tritos j d w p origen socio paso_origen paso_socio', socios)
    escribir(args.salida/'visitasMixtas.csv', 'padre binarias tritos libres nivel',
             ((r, *mixtas[r]) for r in sorted(mixtas)))
    directas = {i['padre']: i for i in leer(e/'76.csv')}
    derechas = {(i['padre'], i['b']): i['union'] for i in leer(e/'derecha.csv')}
    cruce = []
    for b in range(15):
        d = 2**373*3**b
        original, resultado = {}, {}
        for r, v in directas.items():
            x = r % 65536
            l = 3**b-(derechas[r, b] if x == LARGA else v[f'hasta_{min(12,b)}']*3**max(0,b-12))
            original[r] = antes[x]*l
            resultado[r] = netas[x]*l
            if r in mixtas:
                n, a, libres, h = mixtas[r]
                if b >= a:
                    if b < h:
                        # En b<12 hay una única columna de nivel a. Puede
                        # haber antiguas de nivel superior, no se usaban aún.
                        assert not columna(r, extras[r][2], 0, b)
                        resultado[r] -= n*3**(b-a)
                    else:
                        resultado[r] -= n*libres*3**(b-h)
            assert 0 < resultado[r] <= original[r]
        vieja = previas[b]
        assert (max(original.values()), sum(original.values()), d) == (
            vieja['abiertas'], vieja['suma'], vieja['denominador'])
        total = sum(resultado.values())
        maximo = max(resultado.values())
        peor = min(r for r in directas if resultado[r] == maximo)
        assert maximo < vieja['abiertas'] and total < vieja['suma']
        cruce.append((b, peor, maximo, d, total, vieja['abiertas']-maximo, vieja['suma']-total,
                      (d-maximo)*10**14//d, (d*6800-total)*10**14//(d*6800),
                      sum(resultado[r] < original[r] for r in directas), len(resultado)))
    escribir(args.salida/'unionAvisos.csv',
             'cifras peor abiertas denominador suma ganadas_peor ganadas_total cobertura_x10a12 '
             'media_x10a12 padres_con_ganancia padres_con_resto', cruce)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for nombre in ('inversas', 'pares', 'evidencia', 'pedidos', 'salida'):
        p.add_argument('--'+nombre, type=Path, required=True)
    p.add_argument('--respuestas', type=Path)
    ejecutar(p.parse_args())
