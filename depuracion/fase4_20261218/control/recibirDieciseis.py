"""Cruzar el recibo de Codex B con las cuentas de 34, de 49 y los mínimos con signo."""
from argparse import ArgumentParser
from csv import DictReader, writer
from hashlib import sha256
from pathlib import Path


def leer(archivo):
    with archivo.open(encoding='utf-8', newline='') as f:
        return list(DictReader(f))


def guardar(archivo, campos, filas):
    with archivo.open('x', newline='') as f:
        w = writer(f, lineterminator='\n')
        w.writerow(campos.split())
        w.writerows(filas)


def comparar(op):
    op.destino.mkdir(exist_ok=False)
    e = op.evidencia
    b = op.fuente
    anteriores = {(int(v['padre']), int(v['nivel'])): int(v['abiertas']) for v in leer(op.parcial)}
    originales = {int(v['binario']): int(v['restantes']) for v in leer(e/'extremosAltura.csv')}
    pares = {int(v['binario']): int(v['nuevas']) for v in leer(e/'saldo34.csv')}
    bases = {int(v['padre']): v for v in leer(e/'76.csv')}
    derechas = {(int(v['padre']), int(v['b'])): int(v['union']) for v in leer(e/'derecha.csv')}
    minimos = {int(v['padre']): v for v in leer(e/'minimos373.csv')}
    assert len(anteriores) == 102000 and len(bases) == 6800 and set(bases) == set(minimos)
    recibidos = {}
    for nombre, campo in (('Saldo', 'despues'), ('Cruces', 'despues'), ('Pendientes', 'abiertas')):
        ruta = b/f'CodexB{nombre}16.csv'
        for v in leer(ruta):
            k = int(v['padre']), int(v.get('nivel', 14))
            actual = int(v[campo])
            assert k in anteriores and 0 < actual < anteriores[k]
            assert recibidos.setdefault(k, actual) == actual
    assert len(recibidos) == 75+5+446-5
    balance = []
    resumen = leer(b/'CodexBUnion16.csv')
    antes34 = leer(e/'unionCierre.csv')
    antes49 = leer(e/'recibo49/balance.csv')
    assert len(resumen) == len(antes34) == len(antes49) == 15
    saldo = {}
    for u, v, z in zip(antes34, antes49, resumen):
        i = int(z['nivel'])
        n = 3**i << 373
        assert int(u['cifras']) == i == int(v['nivel']) == len(balance)
        assert int(z['denominador']) == n == int(v['denominador']) == int(u['denominador'])
        previos = {}
        grupo = {}
        for r in bases:
            a = r % 65536
            libres = 3**i - (derechas[r, i] if a == 65535 else
                             int(bases[r][f'hasta_{min(i, 12)}'])*3**max(0, i-12))
            previos[r] = (originales[a]-pares.get(a, 0))*libres
            c = anteriores[r, i]
            assert 0 < c < previos[r]
            actual = recibidos.get((r, i), c)
            if i:
                actual = min(actual, 3*saldo[r, i-1])
            saldo[r, i] = grupo[r] = actual
        assert sum(previos.values()) == int(u['suma']) and max(previos.values()) == int(u['abiertas'])
        s = int(z['suma'])
        assert 0 < s <= sum(grupo.values()) and s < int(v['suma_B'])
        peor = max(grupo.values())
        gana = min(r for r in grupo if grupo[r] == peor)
        superan = {r for r in grupo if grupo[r]*10**7 < n}
        eran = {r for r in previos if previos[r]*10**7 < n}
        assert eran <= superan and peor == int(z['abiertas']) and gana == int(z['peor'])
        assert len(superan) == int(z['superan'])
        assert (n-peor)*10**14//n == int(z['cobertura'])
        assert (6800*n-s)*10**14//(6800*n) == int(z['media'])
        balance.append((i, n, gana, peor, s, sum(grupo.values()), int(z['cobertura']),
                        int(z['media']), len(eran), len(superan)))
    guardar(op.destino/'balance.csv',
            'nivel denominador peor maximo suma_B suma_parcial piso media_B superaban_218 superan', balance)
    faltan = sorted(set(bases)-superan)
    assert len(faltan) == 446 and len({r % 65536 for r in faltan}) == 92
    assert all(recibidos[r, 14] == grupo[r] for r in faltan)
    lista = []
    for r in faltan:
        x = minimos[r]
        espacio = grupo[r]-(n-1)//10**7
        assert espacio > 0 and (grupo[r]-espacio)*10**7 < n <= (grupo[r]-espacio+1)*10**7
        lista.append((r, r % 65536, previos[r], anteriores[r, 14], grupo[r], espacio,
                      int(x['t']), int(x['origen']), int(x['rechazo'])-16))
    guardar(op.destino/'pendientes.csv',
            'padre cabecera en_218 parcial_332 recibida por_ganar t origen K_rechazo', lista)
    guardar(op.destino/'cruces.csv', 'padre en_218 parcial_332 parcial_actual',
            [(r, previos[r], anteriores[r, 14], grupo[r]) for r in sorted(superan-eran)])
    with (op.destino/'fuentesB.sha256').open('x') as f:
        for tipo in ('Saldo', 'Cruces', 'Pendientes', 'Union'):
            ruta = b/f'CodexB{tipo}16.csv'
            print(sha256(ruta.read_bytes()).hexdigest(), ruta.name, sep='  ', file=f)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for valor in ('evidencia', 'fuente', 'parcial', 'destino'):
        p.add_argument('--'+valor, type=Path, required=True)
    comparar(p.parse_args())
