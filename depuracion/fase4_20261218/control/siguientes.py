"""Primer parámetro fuera del cierre finito por D, L y R en los quince niveles."""
from argparse import ArgumentParser
from collections import defaultdict, Counter
from pathlib import Path
from subprocess import Popen, PIPE
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from intervaloVisita import salto
from prolongarVisitas import precio
from ventanaBandas import completar, recorrer


def ficha(r, t, j, u, limite):
    x = r+589824*t
    z, w = salto(x, j)
    filas = {}

    def resolver(nodo):
        a, v, b, J = completar(x, z, w, j, u, nodo)
        assert J <= j+limite and a >= x >= 10**9 and v % 3
        if 3**b < (1 << J):
            assert 0 < v < a
            pasos = [(0, 0, v)]+[(-1,-1,0)]*2
            k = 0
            g = 0
        else:
            ruta = recorrer(a, v, b, J, u, 14)
            g = max(0, ruta[0]-b-2) if ruta else u-1
            if g == u-1:
                pasos = [(-1, -1, 0)]*3
                k = u-1
            else:
                pasos = [precio(a, v, J, b, u)]
                def nivel(c, m):
                    return u-1 if c[0] < 0 else max(0, c[0]-m-2)
                k = nivel(pasos[0], b)
                if g < k:
                    pasos.extend((precio(a, v//3, J, b-1, u),
                                  precio(a, 3*v+v%3, J, b+1, u)))
                    k = min(k, max(nivel(pasos[1], b-1), nivel(pasos[2], b+1)))
                else:
                    pasos.extend([(-1,-1,0)]*2)
        assert g <= k
        filas[nodo] = (r,t,nodo,b,g,k,*(i for terna in pasos for i in terna))

    def intervalo(nodo):
        _,_,_,_,g,k,*resto = filas[nodo]
        if 2*nodo not in filas:
            return g,k
        a,b = intervalo(2*nodo)
        c,d = intervalo(2*nodo+1)
        assert max(b,d) <= k
        return max(g,a,c),max(b,d)

    resolver(1)
    for i in range(limite+1):
        lo,hi = intervalo(1)
        if lo == hi:
            return lo, [(*f[:6], *intervalo(n), *f[6:]) for n,f in filas.items()]
        for n in list(filas):
            if n >= 1 << i and filas[n][4] < filas[n][5] and i < limite:
                resolver(2*n)
                resolver(2*n+1)
    raise ValueError((r,t,lo,hi,limite))


def buscar(op):
    u = 2+op.tritos
    referencia = {f['padre']:f['finito'] for f in leer(op.perfil)}
    orden = {f['padre']:f['t'] for f in leer(op.minimos)}
    assert sorted(referencia) == sorted(orden) and len(orden) == 6800
    pendientes = {r:t+1 for r, t in orden.items() if referencia[r] <= op.tritos}
    niveles = {r:[t]*referencia[r] for r, t in orden.items()}
    arboles = []
    pasos = defaultdict(list)
    lote = 0
    with Popen([str(op.giro.resolve()), str(op.bits), str(op.hilos)],
               stdin=PIPE, stdout=PIPE, text=True) as proc:
        while pendientes:
            lote += 1
            if lote == 1 and op.inicial:
                filas = [list(map(int, v.split())) for v in op.inicial.read_text().splitlines()]
            else:
                print(len(pendientes), file=proc.stdin)
                for r, desde in pendientes.items():
                    print(r, desde, file=proc.stdin)
                proc.stdin.flush()
                filas = [list(map(int, proc.stdout.readline().split())) for _ in pendientes]
            assert [r for r,t in filas] == list(pendientes)
            nuevo = {}
            print('Ronda', lote, 'padres', len(filas), flush=True)
            for r,t in filas:
                assert pendientes[r] <= t < (1 << op.bits)
                b, datos = ficha(r,t,op.fecha,u,op.profundidad)
                arboles.extend(datos)
                pasos[r].append(t)
                niveles[r].extend([t]*max(0,b-len(niveles[r])))
                if b <= op.tritos:
                    nuevo[r] = t+1
            pendientes = nuevo
            print('Restan',len(nuevo),'candidatos nuevos',sum(map(len,pasos.values())),flush=True)
        print(0, file=proc.stdin, flush=True)
        assert proc.wait() == 0
    with op.intervalos.open('w') as f:
        for r in sorted(pasos):
            for t in [orden[r], *pasos[r]]:
                print(r, t, file=f)
    escribir(op.salida/'arboles.csv',
             'padre t nodo peso bandas local minimo maximo pD dD yD pL dL yL pR dR yR', sorted(arboles))
    assert all(len(f)==op.tritos+1 for f in niveles.values())
    escribir(op.salida/'primeros.csv',
             'padre signo '+' '.join('nivel'+str(i) for i in range(op.tritos+1)),
             [(r,orden[r],*niveles[r]) for r in sorted(orden)])
    print('Candidatos por padre', Counter(map(len,pasos.values())))
    print('Consultas por nodo',Counter(f[2] for f in arboles))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for nombre in ('minimos','perfil','giro','salida','intervalos'):
        p.add_argument('--'+nombre,type=Path,required=True)
    p.add_argument('--inicial',type=Path)
    for campo in ('tritos','fecha','bits','profundidad','hilos'):
        p.add_argument('--'+campo,type=int,required=True)
    buscar(p.parse_args())
