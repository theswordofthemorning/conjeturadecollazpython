"""Mínimo con fechas del origen no acotadas y mínimo de cola máxima por padre."""
from argparse import ArgumentParser
from csv import DictReader
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from intervaloVisita import salto
from centrosDobles import coste


def cifras(ruta, tipo):
    with ruta.open(encoding='utf-8') as g:
        for v in DictReader(g):
            k = v.pop('tipo')
            if k == tipo:
                yield {n: int(s) for n, s in v.items()}


def reservas(e, b):
    # La selección, la prueba S y los dos recuentos se reproducen
    # con los dos programas de Codex B. Aquí se cotejan la columna,
    # el coste al prolongarla y la cobertura de las 102000 entradas.
    viejas = {f['id']: f for f in cifras(b/'CodexBCentros/CodexBColumnas.csv', 'minimos')}
    nuevas = {f['id']: f for f in leer(b/'CodexBPlazo/CodexBAmpliadas.csv')}
    signo = {f['padre']: f['t'] for f in leer(e/'minimos373.csv')}
    cajas = {}
    for path, origen, base in [('CodexBCentros/CodexBReservas.csv', 'minimos', viejas),
                               ('CodexBPlazo/CodexBConteo.csv', 'plazo', nuevas)]:
        for datos in cifras(b/path, origen):
            f = base.pop(datos['id'])
            n = f['nodo']
            if origen == 'minimos':
                r = f['id']
                t, alto = signo[r], f['b']
            else:
                r, t, alto = f['padre'], f['t'], f['hasta']
            j, w = datos['j'], datos['w']
            J = j-n.bit_length()+1
            assert J == 389 or (J, r, t) == (687, 287983, 22345527)
            assert datos['b'] == 14 and datos['nodo'] == n and 0 <= f['q'] < 3**(14-alto)
            x = r+589824*t
            # Identificar el origen mínimo de la subclase binaria por búsqueda
            # en el período completo, con hasta cuatro bits adicionales.
            encontrados = []
            for i in range(1 << (j-J)):
                a = x+((i*3**(alto+2)) << J)
                z, v = salto(a, J)
                codigo = 1
                for _ in range(j-J):
                    codigo = 2*codigo+z%2
                    v += z % 2
                    z = (z+1)*3//2-1 if z % 2 else z//2
                if codigo == n:
                    encontrados.append((a, z, v))
            [(a, z, v)] = encontrados
            q = f['q']*3**(alto+2)
            assert salto(a+(q << j), j) == (z+3**w*q, w) and v == w
            assert 3**w > 2**j and datos['s0'] == 26
            precio = Fraction(1 << 26, 3**16)
            uso = Fraction(0)
            for k in range(8):
                uso += datos['a'+str(k)]*coste(precio, 10)
                precio *= 2
            uso += 4/(3*precio**2)+(j+26+8+8)/(5*precio)
            assert uso < 1 and (J, r, t) not in cajas
            cajas[J, r, t] = (alto, 1-uso)
        assert not base
    assert len(cajas) == 7645 and cajas[687, 287983, 22345527][0] == 14
    return cajas


def evaluar(op):
    e = op.evidencia
    abiertas = reservas(e, op.codexB)
    print('Reservas a toda precisión', len(abiertas), 'mínima en la columna elegida',
          min(s for b, s in abiertas.values()))
    familias = leer(e/'dobles/familias.csv')
    with (op.dobles/'costes.csv').open(encoding='utf-8') as f:
        limites = {(int(v['padre']), int(v['u'])-2): Fraction(v['reserva']) for v in DictReader(f)}
    assert len(limites) == 242 and min(limites.values()) > 0
    largas = {}
    for v in familias:
        for b in range(v['hasta']+1):
            r = v['padre']
            assert (r, b) in limites
            if v['resto'] == 2:
                largas[r, b] = v['t']
    assert len(largas) == 197
    m = []
    cambios = []
    estratos = [[] for _ in range(15)]
    chicos = []
    for f in leer(e/'siguientes/primeros.csv'):
        r = f['padre']
        z, w = salto(r, 16)
        assert z % 3 and w > 0 and 1 < r < 589824
        # En t=0 el margen del criterio formal puede fallar.
        a = r
        for i in range(1, 390):
            a = a//2 if a % 2 == 0 else (3*a+1)//2
            if a < r:
                chicos.append((r, i, a))
                break
        else:
            raise ArithmeticError(r)
        primeros = []
        for b in range(15):
            t = f['nivel'+str(b)]
            assert abiertas[389, r, t][0] >= b
            prim = min(t, largas.get((r, b), t))
            if prim < t:
                cambios.append((r, b, f['signo'], prim, t))
            assert f['signo'] <= prim
            estratos[b].append((prim, r, f['signo'], t))
            primeros.append(prim)
        assert primeros == sorted(primeros)
        m.append((r, *primeros))
    assert len(m) == 6800 and len(cambios) == 183
    assert min(min(f[1:]) for f in m) >= 2
    cajas = {(r, t) for r, *fila in m for t in fila}
    plazos = leer(e/'siguientes/plazos.csv')
    assert all(v['rechazo'] <= 688 for v in plazos if (v['padre'], v['t']) in cajas)
    assert {(v['padre'], v['t']) for v in plazos} >= cajas
    assert all(r != 287983 or all(t == 22345527 for t in fila) for r, *fila in m)
    resumen = []
    for b, estrato in enumerate(estratos):
        minimo = min(estrato)
        mayor = max(estrato)
        resumen.append((b, sum(t > s for t, r, s, a in estrato),
                        sum(t < a for t, r, s, a in estrato),
                        minimo[1], minimo[0], mayor[1], mayor[0],
                        sum(t for t, r, s, a in estrato)))
    escribir(op.salida/'primeroH.csv', 'padre '+' '.join('nivel'+str(b) for b in range(15)), m)
    escribir(op.salida/'cambios.csv', 'padre b signo H estrella', cambios)
    escribir(op.salida/'resumen.csv', 'b suben antes_que_estrella padre_min minimo padre_max maximo suma', resumen)
    print('Entradas', 15*len(m), 'distintas', len(cajas), 'cambios', len(cambios),
          'casos de t cero', len(chicos), 'mayor plazo en ellos', max(i for r, i, a in chicos))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('evidencia', 'dobles', 'codexB', 'salida'):
        p.add_argument('--'+c, type=Path, required=True)
    evaluar(p.parse_args())
