"""Adelanto mínimo en las 16 fechas T. Coste ternario y generador para Lean."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import groupby
from pathlib import Path


M = 589824
DELTA = {2:4, 3:6, 4:7, 5:9}


@lru_cache(None)
def coste(y, u):
    if not u:
        return 0
    if not y%3:
        return 1000000
    # En cada nivel una de las dos primeras brechas posibles deja una unidad.
    mejor = 4*u+1
    for g in range(3-y%3,mejor,2):
        if g+u-1 > mejor:
            break
        x = ((y<<g)-1)//3
        mejor = min(mejor,g+coste(x%3**(u-1),u-1))
    assert mejor <= 4*u
    return mejor


def ganadores(y, u):
    if not u:
        yield y
        return
    valor = coste(y%3**u,u)
    assert valor < 1000000
    for g in range(3-y%3,valor-u+2,2):
        x = ((y<<g)-1)//3
        if g+coste(x%3**(u-1),u-1) == valor:
            yield from ganadores(x,u-1)


def paso(x):
    return (3*x+1)//2 if x%2 else x//2


def ley(a, h):
    r = ((a+1) & - (a+1)).bit_length()-1
    if (a==51327 and h>=15) or (a==125055 and h>=16):
        return 2,-9
    return {
        1: (2,-7), 3: (3,3), 7: (3,1),
        0: (4,9) if h<=r+1 else (3,9),
        6: (5,33) if h<=r+1 else (2,3)
    }[a%9]


def posiciones(a):
    x, w = a, 0
    for h in range(1,17):
        w += x%2
        x = paso(x)
        c = coste(x%3**(w+2),w+2)-h-2
        aditivos = tuple(sorted(9*y-2**(c+2)*a for y in ganadores(x,w+2)))
        principal = ley(a,h)
        assert c == principal[0] and principal[1] in aditivos
        assert 1 <= len(aditivos) <= 2
        d = DELTA[c]
        p = 3**(d-2)
        testigos = {}
        for b in aditivos:
            inicial = 2**(c+2)*a+b
            assert inicial % 9 == 0
            t = (-(inicial//9+1)*pow(2,-(c+18),p))%p
            n = a+M*t
            u = (2**(c+2)*n+b)//9
            assert (u+1)%p == 0
            m = 2**(d-2)*((u+1)//p)-1
            assert 0<m<n
            v, llegadas = m, 0
            for _ in range(h+c+d):
                llegadas += v%2
                v = paso(v)
            assert w+d == llegadas
            assert x+2**(16-h)*3**(w+2)*t == v
            assert t not in testigos
            testigos[t] = m
        yield h,c,aditivos,tuple(sorted(testigos.items()))


def grupo(a, cuenta, fechas, empates, detalles):
    datos = list(posiciones(a))
    for h,c,b,_ in datos:
        cuenta[a%9,c,b] += 1
        fechas[h,DELTA[c]] += 1
    filas = []
    for key,sublista in groupby(datos,key=lambda r:r[1:]):
        c,b,ts = key
        pares = list(sublista)
        i, j = pares[0][0], pares[-1][0]
        d = DELTA[c]
        p = 3**(d-2)
        (r,m),(s,v) = ts[0],ts[-1]
        fila = (a,i,j,c,d,p,r,s,m,v)
        detalles.append(fila)
        if len(ts)>1:
            empates.append((a,i,j,c,d,b[0],b[1],r,s))
        filas.append(f'⟨{i},{j},{d},⟨{p},{r},{s}⟩,{i+c+d},{m},{v}⟩')
    return f'({a},['+','.join(filas)+'])'


def escribir_csv(ruta, columnas, filas):
    with ruta.open('w') as f:
        print(columnas,file=f)
        for fila in sorted(filas):
            print(*fila,sep=',',file=f)


def preparar(args):
    orden = list(map(int,args.orden.read_text().split()))
    padres = [int(l.split()[0]) for l in args.padres.read_text().splitlines()]
    assert len(set(padres)) == len(padres) == 6800 and sorted(orden) == sorted(padres)
    cuenta, fechas, empates, detalles = Counter(),Counter(),[],[]
    textos = [grupo(a,cuenta,fechas,empates,detalles) for a in orden]
    escribir_csv(args.empates,'a,desde,hasta,c,delta,b1,b2,t1,t2',empates)
    escribir_csv(args.tramos,'a,desde,hasta,c,delta,p,t1,t2,m1,m2',detalles)
    print('fechas',sum(cuenta.values()),'tramos',len(detalles),'padres con empate',len(set(f[0] for f in empates)))
    print('resto, coste, aditivos, cortes')
    for k,n in sorted(cuenta.items()):
        print(*k,n)
    print('h Delta4 Delta6 Delta7 Delta9')
    for h in range(1,17):
        print(h,*[fechas[h,d] for d in (4,6,7,9)])
    generar(textos,args.destino,args.bloque)


CABECERA = '''import BandasImpares
namespace CortesImpares
open BandasImpares IntervaloImpar
set_option maxHeartbeats 60000000
set_option maxRecDepth 40000
'''


def generar(datos, carpeta, bloque):
    carpeta.mkdir(exist_ok=True)
    total = (len(datos)+bloque-1)//bloque
    for i in range(total):
        casos = ',\n  '.join(datos[i*bloque:(i+1)*bloque])
        texto = CABECERA+f"""
def ls{i} : List Grupo := [
  {casos}]
theorem ok{i} : ls{i}.all bueno=true := by decide +kernel
end CortesImpares
"""
        (carpeta/f'CorteImpar{i}.lean').write_text(texto)
    nombres = [f'CorteImpar{i}' for i in range(total)]
    prim = '\n'.join('import '+nombre for nombre in nombres)
    lista = f'ls{total-1}'
    prueba = f'ok{total-1}'
    for i in reversed(range(total-1)):
        lista = f'ls{i} ++ ({lista})'
        prueba = f'agrega ok{i} ({prueba})'
    texto = prim+'\nimport QuinceMenos\n'+CABECERA+f"""
def lista : List Grupo := {lista}
theorem completa : lista.map Prod.fst=QuinceMenos.pendientes := by decide +kernel
theorem correcta : lista.all bueno=true := by
  unfold lista
  exact {prueba}
theorem universal {{a h : Nat}} (ha : a ∈ QuinceMenos.pendientes) (p : 1≤h) (q : h≤16) :
    ∃ g ∈ lista, g.1=a ∧ ∃ f ∈ g.2, Comprobado a h f := by
  rw [← completa] at ha
  exact resultado correcta ha p q
end CortesImpares
#print axioms CortesImpares.completa
#print axioms CortesImpares.correcta
#print axioms CortesImpares.universal
"""
    (carpeta/'CortesImpares.lean').write_text(texto)
    (carpeta/'lista_compilar.txt').write_text('\n'.join(nombres+['CortesImpares'])+'\n')


if __name__ == '__main__':
    p = ArgumentParser()
    for campo in ('padres','orden','empates','tramos','destino'):
        p.add_argument('--'+campo, type=Path,required=True)
    p.add_argument('--bloque',type=int,choices=range(5,401),required=True)
    preparar(p.parse_args())
