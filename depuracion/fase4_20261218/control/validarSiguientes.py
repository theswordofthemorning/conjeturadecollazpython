"""Contraste de los primeros parámetros sin cierre finito por las tres filas."""
from argparse import ArgumentParser
from collections import defaultdict, Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from leerMinimos import revisar
from potenciasBandas import evaluar
from separarVisitas import alzar, fecha
from potenciasVisita import camino
from ventanaBandas import recorrer


def comprobar_nodo(r, t, f, j, u):
    x = r+589824*t
    ruta, w = camino(x, j)
    a, J, z, v = alzar(x, j, ruta[-1], w, u, map(int, bin(f['nodo'])[3:]))
    peso, g, *_ = evaluar(a, J, u)
    assert v == f['peso'] == peso and g == f['bandas']
    k = u-1
    for i, (letra, V, b) in enumerate((('D', z, v), ('L', z//3, v-1), ('R', 3*z+z%3, v+1))):
        q = (f['p'+letra], f['d'+letra], f['y'+letra])
        if not i and g == u-1 or i and g == k:
            assert q == (-1, -1, 0)
            continue
        p, d, y = fecha(a, J, V, b, u)
        assert (p, d, y) == q
        nivel = u-1 if p < 0 else max(0, p-b-2)
        if p >= 0:
            zr, i0 = camino(y, d)
            assert zr[-1] == V and i0 == p and 0 < y < a
            assert 3**b << d <= 3**p << J
        if not i:
            k = nivel
        elif i == 1:
            lado = nivel
        else:
            k = min(k, max(lado, nivel))
    assert g <= k == f['local']
    return g, k


def arbol(op):
    datos = defaultdict(dict)
    for f in leer(op.salida/'arboles.csv'):
        r, t, n = f['padre'], f['t'], f['nodo']
        assert n not in datos[r,t]
        datos[r,t][n] = f
    umbrales = defaultdict(dict)
    for (r, t), nodos in datos.items():
        cotas = {}
        for n in sorted(nodos, reverse=True):
            f = nodos[n]
            a, b = comprobar_nodo(r, t, f, op.fecha, op.tritos+2)
            if 2*n in nodos:
                i, j = cotas[2*n]
                h, k = cotas[2*n+1]
                a, b = max(a, i, h), min(b, max(j, k))
            assert a <= b and (a, b) == (f['minimo'], f['maximo'])
            cotas[n] = a,b
        a, b = cotas[1]
        assert a == b
        umbrales[r][t] = a
    return umbrales


def calcular(op):
    previo = {f['padre']: f['finito'] for f in leer(op.perfil)}
    minimos = {f['padre']: f['t'] for f in leer(op.minimos)}
    otros = arbol(op)
    asignados = {r:tuple(min(t for t, k in {m: previo[r], **otros[r]}.items() if k > b)
                         for b in range(op.tritos+1)) for r, m in minimos.items()}
    assert len(asignados) == 6800
    perfiles = leer(op.salida/'primeros.csv')
    assert len(perfiles) == 6800 and [v['padre'] for v in perfiles] == sorted(minimos)
    for v in perfiles:
        r = v['padre']
        assert v['signo'] == minimos[r] and tuple(v.values())[2:] == asignados[r]
    with op.intervalos.open() as f:
        entradas = [tuple(map(int,l.split())) for l in f]
    assert entradas == [(r,t) for r in sorted(otros) if otros[r]
                        for t in [minimos[r],*sorted(otros[r])]]
    fichas = []
    plazos = []
    for r, tabla in sorted(asignados.items()):
        for t in sorted(set(tabla)|{minimos[r]}|set(otros[r])):
            f = revisar(r+589824*t, op.descenso)
            assert f[0] > op.fecha and f[1] <= 688
            niveles = [b for b, a in enumerate(tabla) if a == t]
            if niveles:
                assert niveles == list(range(min(niveles), max(niveles)+1))
            rango = (min(niveles), max(niveles)) if niveles else (-1, -1)
            plazos.append((r,t,*rango,*f))
            if t != minimos[r] and niveles:
                fichas.append((r,t,*f[:2]))
    escribir(op.salida/'plazos.csv', 'padre t desde hasta rechazo descenso peso menor', plazos)
    escribir(op.salida/'nuevos.csv', 'padre t rechazo primer_descenso', fichas)
    resumen = []
    for b in range(op.tritos+1):
        pares = [(a[b], r) for r, a in asignados.items()]
        cuantas = Counter(n for r, a in asignados.items() for n in
                          [int(a[b] != minimos[r])])
        inferior, ri = min(pares)
        superior, rs = max(pares)
        fila = (b,cuantas[1],ri,inferior,rs,superior,sum(t for t,r in pares))
        resumen.append(fila)
        assert cuantas[1] == sum(v <= b for v in previo.values())
    escribir(op.salida/'resumen.csv', 'nivel aumentan padre_min t_min padre_max t_max suma', resumen)
    j = 687
    x = 13179928405231
    assert x == 287983+589824*22345527
    assert set(asignados[287983]) == {22345527}
    trayectoria, w = camino(x, j)
    assert w == 434 and trayectoria[-1] == 24150747554578
    assert evaluar(x,j,op.tritos+2,1024)[1] == op.tritos+1
    assert recorrer(x,trayectoria[-1],w,j,op.tritos+2,14) is None
    print('Revisados',len(plazos),'candidatos, nuevos mínimos distintos',len(fichas))
    print('Extremos',resumen[0],resumen[-1])
    print('S en fecha 687',x,w,trayectoria[-1])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('minimos','perfil','salida','intervalos'):
        p.add_argument('--'+c,type=Path,required=True)
    for c in ('fecha','tritos','descenso'):
        p.add_argument('--'+c,type=int,required=True)
    calcular(p.parse_args())
