"""Primer corte con reloj (d+1, 3d+1). Enumeración por congruencias y tablas Lean."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


def v2(n):
    return (n & -n).bit_length()-1


def fecha(a):
    r = v2(a+1)
    return {0: 3 if r < 4 else 4, 1: 2, 3: 3, 6: min(r,5), 7: 3}[a%9]


def palabra(n, u):
    g = []
    for _ in range(u):
        y = 3*n+1
        g.append(v2(y))
        n = y >> g[-1]
    return tuple(g), n


def forma(g):
    h, a = 0, 0
    for b in g:
        a = 3*a+2**h
        h += b
    return h, a


@lru_cache(None)
def visitas(x, g):
    """Tuplas (q,i,brechas,multiplicador,aditivo). n≡x+9i módulo 9·3^q."""
    u = len(g)
    h, a = forma(g)
    limite = 3*(u-1)+1
    v = 3**u
    mod = 3**limite
    y = (v*x+a)*pow(2,-h,mod)%mod
    largo = h+(3**(limite-u)).bit_length()-1
    filas = set()

    def bajar(s, b, w):
        j = len(w)
        if (2**s*y-b)%3**min(j,u+2):
            return
        if v*2**s <= 3**j*2**h:
            alpha = Fraction(v*2**s, 2**h*3**j)
            beta = Fraction(a*2**s-b*2**h, 2**h*3**j)
            if alpha < 1 or beta < 0:
                assert alpha < 1 and beta < 0 and j>u+2
                q = j-u-2
                i = (b-2**s*y)//3**(u+2)*pow(2,h-s,3**q)%3**q
                assert forma(w) == (s,b)
                filas.add((q,i,w,alpha,beta))
        for e in range(1,largo-s-(limite-j-1)+1) if j<limite else ():
            bajar(s+e, 2**e*b+3**j, (e,)+w)
    bajar(0,0,())
    return sorted(filas)


def sitio(w, alpha, beta):
    for i in range(1,len(w)+1):
        h, a = forma(w[:i])
        l, b = 3**i*alpha/2**h, (3**i*beta+a)/2**h
        if l == b+1 and l in (1, 2, 3, Fraction(3,2)):
            return {1:'n', 2:'2n+1', 3:'3n+2', Fraction(3,2):'Tn'}[l]
    raise ValueError((w,alpha,beta))


def ficha(x, g, n, filas):
    d = len(g)-1
    q, i, w, alpha, beta = filas[0]
    h1, h = sum(g), sum(g[:-1])
    k, p = 18*2**h1, 3**q
    t = (i-(n-x)//9)*pow(k//9,-1,p)%p
    m = alpha*(n+k*t)+beta
    assert m.denominator == 1 and 0<m<n+k*t
    m = m.numerator
    assert palabra(n+k*t,d+1) == (g,palabra(m,len(w))[1])
    assert palabra(m,len(w))[0] == w
    e = 589824//k
    inv = pow(e,-1,p)
    j = (e*inv-1)//p
    return d,h,n,k,k//2**h,p,t,sum(w),m,h1,k*p//2**h1,e,inv,j,p-inv,e-j


def pequeno(n, d):
    """Búsqueda física sin la comparación de precios para n<100."""
    y = palabra(n,d+1)[1]
    return any(palabra(m,j)[1] == y for m in range(1,n,2) for j in range(3*d+2))


def preparar(ruta, lean, soporte):
    padres = [int(l.split()[0]) for l in ruta.read_text().splitlines()]
    assert len(set(padres)) == len(padres) == 6800
    assert all(a%4 == 3 for a in padres)
    assert Fraction(243,256)*Fraction(301,300)**15 < 1
    for e in range(-6,11):
        k = next(k for k in range(-15,20) if Fraction(2)**k>Fraction(3)**e)
        assert Fraction(3)**e/Fraction(2)**k <= Fraction(243,256)
    grupos = defaultdict(list)
    for a in padres:
        d = fecha(a)
        g = palabra(a,d+1)[0]
        h1 = sum(g)
        assert h1 <= 15 and all(not visitas(a%9,g[:l]) for l in range(1,d+1))
        grupos[a%9,g,a%(18*2**h1)].append(a)
    print('padres',len(padres),'grupos',len(grupos),'fechas',sorted(Counter(map(fecha,padres)).items()))
    controles = []
    bases = {}
    pesos = Counter()
    familias = defaultdict(set)
    cifras = Counter()
    tabla = Counter()
    distintas = set()
    for (x,g,n),asignados in sorted(grupos.items()):
        filas = visitas(x,g)
        assert filas
        d = len(g)-1
        controles.append(ficha(x,g,n,filas))
        vetos = {}
        for q,i,w,l,b in filas:
            a = n+18*2**sum(g)*((i-(n-x)//9)*pow(2,-sum(g)-1,3**q)%3**q)
            m = l*a+b
            assert m.denominator==1 and 0<m<a and a%(9*3**q)==x+9*i
            assert palabra(m.numerator,len(w)) == (w,palabra(a,d+1)[1])
            destino = sitio(w,l,b)
            cifras[destino] += 1
            distintas.add((l,b))
            vetos.setdefault((q,i),(l,b,destino))
        primitivos = tuple((q,i,*datos) for (q,i),datos in vetos.items()
                           if not any((r,i%3**r) in vetos for r in range(q)))
        masa = sum(Fraction(1,3**q) for q,i,*_ in primitivos)
        for a in asignados:
            r = v2(a+1)
            tipo = x,d,min(r,d+1) if x in (0,6) and d>=4 else 0
            if tipo in bases:
                assert primitivos == bases[tipo]
            bases[tipo] = primitivos
            tabla[tipo] += 1
            pesos[d] += masa
            if a<100:
                for j in range(d+1):
                    assert pequeno(a,j) == (j==d and any(a%(9*3**q)==x+9*i for q,i,*_ in primitivos))
            for q,i,l,b,destino in primitivos:
                familias[l,b].add(tipo)
    print('palabras',sum(cifras.values()),sorted(cifras.items()),'afines',len(distintas))
    print('tipo (n_mod9,d,r_recortada), padres, cilindros, proporcion')
    with soporte.open('w') as f:
        print('x,d,r,q,i,multiplicador,aditivo,sitio',file=f)
        for tipo,v in sorted(bases.items()):
            masa = sum(Fraction(1,3**q) for q,i,*_ in v)
            print(tipo,tabla[tipo],len(v),masa)
            x,d,r = tipo
            for q,i,l,b,destino in v:
                print(x,d,r,q,i,l,b,destino,sep=',',file=f)
    print('filas comprimidas',sum(map(len,bases.values())),'afines',len(familias),
          'promedio',sum(pesos.values())/len(padres))
    tabla_lean = ',\n  '.join('⟨'+','.join(map(str,r))+'⟩' for r in controles)
    lean.write_text(CABECERA+tabla_lean+FINAL)


CABECERA = """import QuinceMenos
import ReglaImpar
namespace MuestraImpar
open QuinceMenos ReglaImpar FechaImpar
set_option maxHeartbeats 60000000
set_option maxRecDepth 25000
def tabla : List Ficha := [
  """

FINAL = """]
def primera (a : Nat) : Nat :=
  match a%9 with
  | 1 => 2
  | 0 => if (a+1)%16=0 then 4 else 3
  | 6 => if (a+1)%8≠0 then 2 else if (a+1)%16≠0 then 3 else
         if (a+1)%32≠0 then 4 else 5
  | _ => 3

def sirve (a : Nat) (f : Ficha) :=
  decide (a%f.k=f.n ∧ primera a=f.d ∧ 1≤f.p ∧ f.p≤2187)

theorem fichas : tabla.all verificar=true := by decide +kernel
theorem cubiertas : pendientes.all (fun a => tabla.any (sirve a)) = true := by decide +kernel
theorem evidencia {a : Nat} (ha : a ∈ pendientes) :
    ∃ p, 1≤p ∧ p≤2187 ∧ PrimeraFecha a (primera a) p := by
  obtain ⟨f,hf,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp cubiertas a ha)
  simp only [sirve,decide_eq_true_eq] at e
  have p := correcto (List.all_eq_true.mp fichas f hf) (a/f.k)
  rw [← e.1, Nat.mod_add_div, ← e.2.1] at p
  exact ⟨f.p,e.2.2.1,e.2.2.2,p⟩

end MuestraImpar
#print axioms MuestraImpar.fichas
#print axioms MuestraImpar.cubiertas
#print axioms MuestraImpar.evidencia
"""


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--padres', type=Path, required=True)
    p.add_argument('--lean', type=Path, required=True)
    p.add_argument('--soporte', type=Path, required=True)
    opciones = p.parse_args()
    preparar(opciones.padres,opciones.lean,opciones.soporte)
