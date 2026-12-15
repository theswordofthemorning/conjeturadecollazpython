"""Contraste por predecesores, con pesos absolutos y extensión de los finales."""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sqlite3

from verificar_enlace_cortes import codificar
from verificar_retorno_estrecho import diagrama, escalas

AQUI = Path(__file__).resolve().parent


def retroceso(k):
    # Las fechas negativas se expresan respecto del comienzo de la ventana.
    t = F(2)**(k+21)
    candidatos = []
    for p in range(-35, 17):
        a = F(3)**p/t
        b = a*F(22001, 22000)
        if b > F(999999, 1000000) and a < F(17, 2):
            candidatos.append((p, b > F(2999997, 2000000), a < F(17, 6)))
    assert 1 <= len(candidatos) <= 2
    return tuple(candidatos)


def calcular(j, registrar_final=None):
    tipos, entradas = diagrama('Una' if j == 1 else 'MarcaCuatro')
    n = len(tipos)
    cero = [0]*n
    r = 23715 if j == 1 else 10472

    @lru_cache(None)
    def arcos(piso, techo):
        return tuple((i, tuple(divmod(a, n) for a in entradas[i]))
                     for i, t in enumerate(tipos) if (piso or t < 2) and (techo or t % 2 == 0))

    def propagar(grilla, origen=None):
        ant = {}
        for h, opciones in enumerate(grilla):
            ahora = {}
            for p, abajo, arriba in opciones:
                v = [0]*n
                if h:
                    par = ant.get(p, cero), ant.get(p-1, cero)
                    for i, padres in arcos(abajo, arriba):
                        for a, u in padres:
                            v[i] += par[a][u]
                else:
                    for i, _ in arcos(abajo, arriba):
                        v[i] = 1 if origen is None else origen[(p-14)*n+i]
                ahora[p] = v
            yield ahora
            ant = ahora

    @lru_cache(None)
    def prolongan(grilla):
        buenos = None
        for capa in reversed(grilla):
            origenes = set()
            for p, x, y in capa:
                for i, padres in arcos(x, y):
                    if buenos is None or (p, i) in buenos:
                        origenes.update((p-a, u) for a, u in padres)
            buenos = origenes
        return tuple(sorted(buenos))

    previos = []
    escala = [retroceso(k) for k in range(-64, 1)]
    for h in range(65):
        t = list(propagar(escala[64-h:]))[-1]
        previos.append([int(x > 0) for x in t[14]+t[15]])
    origen = previos[-1]
    assert sum(origen) == (87 if j == 1 else 34)
    largo = list(escalas(22000, 126990))
    ajuste = list(escalas(270000, 126798))
    assert largo[:129] == ajuste[:129] and largo[0] == escala[-1]
    assert F(1) < F(2**125743, 3**79335) < F(270001, 270000)
    huella = hashlib.sha256()
    base = hashlib.sha256()
    columnas = []
    costes = [[], []]
    for l, vs in enumerate(propagar(largo[:126926], origen)):
        p = largo[l][0][0]
        aux = tuple(tuple((e-p, a, b) for e, a, b in capa) for capa in largo[l+1:l+65])
        antes = sum(map(sum, vs.values()))
        final = sum(vs[p+i][u] for i, u in prolongan(aux) if p+i in vs)
        if registrar_final is not None:
            registrar_final(l, final)
        for h, valor in enumerate((antes, final)):
            base.update(codificar(valor))
            t = valor.bit_length()
            if valor == 1 << (t-1):
                t -= 1
            costes[h].append(t-l*r//100000)
        if l in (125743, 126797):
            assert p == (79349 if l == 125743 else 80014)
            columnas.append(vs[p]+vs[p+1])
    for vs in propagar(ajuste, origen):
        pass
    columnas.append(vs[80014]+vs[80015])
    perfiles = []
    for col in columnas:
        semillas = [a if b else 0 for a, b in zip(col, origen)]
        maximos = []
        for k, (x, y) in enumerate(zip(propagar(largo[:129], semillas), propagar(largo[:129], origen))):
            p = largo[k][0][0]
            u, v = x[p]+x.get(p+1, cero), y[p]+y.get(p+1, cero)
            for valor in u+v:
                huella.update(codificar(valor))
            assert all(b or not a for a, b in zip(u, v))
            maximos.append(max(F(a, b) for a, b in zip(u, v) if b))
        perfiles.append(maximos)
    return previos, costes, list(zip(*perfiles)), base.hexdigest(), huella.hexdigest()

def ejecutar(procesos):
    if procesos == 2:
        from multiprocessing import Pool
        with Pool(2) as grupo:
            return grupo.map(calcular, (1, 4))
    return list(map(calcular, (1, 4)))


def comprobar(datos, base):
    import re
    texto = (AQUI/'evidencia_ventanas_interiores.txt').read_text(encoding='utf-8')
    archivos = ('UnaDatos.lean', 'MarcaCuatroDatos.lean')
    pasos = {}
    perfiles = {}
    estados = {}
    cargos = {}
    for j, nombre, resultado in zip((1, 4), archivos, datos):
        previos, costes, filas, suma, huella = resultado
        assert f'Huellas {j} {suma} {huella}' in texto
        ternas = sorted({tuple(map(int, re.findall('[0-9]+', l)[:3]))
                        for l in (AQUI/nombre).read_text(encoding='utf-8').splitlines()
                        if l.lstrip().startswith('⟨')})
        claves = [(a, z, c) for a in range(2) for z, c, _ in ternas]
        for h, vivos in enumerate(previos):
            assert len(vivos) == len(claves)
            presentes = {k for k, v in zip(claves, vivos) if v}
            for i, u in enumerate(previos[0]):
                if u:
                    estados[j, h, i] = int(claves[i] not in presentes)+2*(not vivos[i])
        for k in (0, 8, 64, 128, 1024, 2448, 2449, 3410, 3411, 4476, 4477, 4487, 4488,
                  8192, 24727, 25781, 125743, 126797, 126925):
            cargos[j, k] = tuple(max(v[:k+1]) for v in costes)
        assert cargos[j, 126925] == ((14, 13) if j == 1 else (17, 14))
        assert costes[1].index(max(costes[1])) == (3411 if j == 1 else 4477)
        perfiles[j] = filas

    @lru_cache(None)
    def ratios(j, k, r):
        a, b, c = perfiles[j][k]
        m = 1 << (r*126797//100000)
        return a/(1 << (r*125743//100000)), b/m, c/m

    @lru_cache(None)
    def intervalo(j, k, r):
        a, _, c = ratios(j, k, r)
        return a, 1-c

    for j, r, plazo, cuota in ((1, 23715, 103, F(83, 100)), (4, 10472, 95, F(15, 16))):
        for k in range(129):
            a, b, c = ratios(j, k, r)
            u, _, v = ratios(j, k, r-1)
            assert a+b > 1 and u+v > 1 and (a+c <= 1) == (k >= plazo)
            if k == plazo:
                assert a <= cuota and c <= 1-cuota
                pasos[j] = [x for x in range(1001) if a <= F(x, 1000) <= 1-c]
    assert pasos[1] == [830] and pasos[4] == list(range(935, 964))

    def leer(nombre):
        for linea in (AQUI/nombre).read_text(encoding='utf-8').splitlines():
            p = json.loads(linea)
            for i, grupo in enumerate(('ninguna', 'formula', 'copa', 'ambas')):
                for x in p[grupo]:
                    yield p['serie'], p['indice'], p['plazo'], x, i

    antiguos = {(s, j, k, x): c >= 2 for s, j, k, x, c in leer('enlace_cortes_20261214.jsonl')
                if s in ('abc_tasa_enlace', 'abc_reparto_enlace')}
    ultimos = {}
    for r, b in ((23716, 32), (23715, 28)):
        for k in range(9):
            grupo = {}
            primero = None
            n = 0
            for l in range(276214, 752345):
                s = (l-k)*r//100000+b
                if s > max(65536, 2372*l//10000):
                    if primero is None:
                        primero = l
                    n += 1
                    grupo[l % 2500] = l
            ultimo = max(grupo.values())
            assert len(grupo) == 2500
            assert f'Intervalo {r} {k} {primero} {ultimo} {476131-n} {n} {ultimo-primero+1-n}\n' in texto
            if k == 8:
                ultimos[r] = grupo
    nombres = ('tramo', 'entrada', 'cargo', 'tasa', 'fase', 'reparto', 'largo', 'exponente')
    votos = {}
    for serie, j, k, x, cod in leer('ventanas_interiores_20261214.jsonl'):
        s = serie.removeprefix('abc_').removesuffix('_interior')
        assert serie == 'abc_'+s+'_interior' and s in nombres
        if s == 'tramo':
            assert j == 2372
            esperado = int(ultimos[23716][x] < k)+2*(ultimos[23715][x] < k)
        elif s == 'entrada':
            esperado = estados[j, k, x]
        elif s == 'cargo':
            a, b = cargos[j, k]
            esperado = int(x >= a)+2*(x >= b)
        elif s in ('tasa', 'fase'):
            a, b, c = ratios(j, k, x)
            antes = antiguos['abc_tasa_enlace', j, k, x] if s == 'tasa' else a+b <= 1
            esperado = int(antes)+2*(a+c <= 1)
        elif s == 'reparto':
            visita = 1 if j in (23715, 23716) else 4
            a, extremo = intervalo(visita, k, j)
            if j in (23716, 10473):
                antes = antiguos['abc_reparto_enlace', visita, k, x]
            else:
                assert not antiguos['abc_tasa_enlace', visita, k, j]
                antes = False
            esperado = int(antes)+2*(a <= F(x, 1000) <= extremo)
        elif s == 'largo':
            t = 65536 if j == 65536 else int(F(x*j, 10**6))
            esperado = int(23716*(x-k) < 100000*(t-31))+2*(23715*(x-k) < 100000*(t-27))
        else:
            viejo = max(F(100000, 23727), F(50*x, 5243))
            nuevo = max(F(10**6, 237245), F(500*x, 52411))
            t = F(5300-k, 1000)
            esperado = int(viejo >= t)+2*(nuevo >= t)
        assert cod == esperado and cod != 1, (serie, j, k, x, cod, esperado)
        assert (serie, j, k, x) not in votos
        votos[serie, j, k, x] = cod
    puntos = {(s, j, k) for s, j, k, x in votos}
    assert len(puntos) == 930 and len(votos) == 350471
    assert len(puntos)-len({(s, j) for s, j, k in puntos}) == 906
    if base:
        with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
            for s in nombres:
                serie = 'abc_'+s+'_interior'
                sql = 'SELECT indice,plazo,resto,formula+2*copa FROM fase3clases WHERE serie=?'
                for j, k, x, cod in db.execute(sql, (serie,)):
                    assert votos.pop((serie, j, k, int(x))) == cod
        assert not votos
    print('Dos visitas, cuatro huellas, 930 puntos, 906 cruces y 350471 votos verificados.',
          'SQLite y lote.' if base else 'Lote.')


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--procesos', type=int, choices=(1, 2), default=1)
    lector.add_argument('--lote', action='store_true')
    args = lector.parse_args()
    comprobar(ejecutar(args.procesos), None if args.lote else args.base)
