"""Revisión de las 527 familias directas y las tres de dos auxiliares."""
from argparse import ArgumentParser
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar
from inicioDesdeCero import leer


def verificar(op):
    destino = op.destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
    nombres = ['UnSigno','FranjaPalabras','IntervaloVisita','UltimoImpar',
               'PrecioLibre','FinDeRacha','DosCierres','AvisoPrevio']
    for ruta in [*BASE, *(FASE/'lean'/(k+'.lean') for k in nombres)]:
        print(compilar(ruta, destino, entorno), flush=True)
    di = leer(op.directas)
    origenes = {(v['padre'],v['t']):v for v in leer(op.arboles)
                if v['nodo']==1 and v['minimo']<=14}
    citas = []
    for v in di:
        r,t,b,j,d,u,y,a,h = v.values()
        f = origenes.pop((r,t))
        assert f['minimo']==b and f['pD']>=0 and f['dD']-d==389-j
        assert a << j <= 3**(2+b) << 389 and (3**(2+b)<<389)%(a<<j)==0
        i,x = divmod(r+589824*t,a<<j)
        assert x==u and y+i*(h<<d)==f['yD'] and min(h,a)>0
        citas.append((j,d,u,y,a,h))
    assert len(citas)==527 and len(origenes)==3
    for n in range(0,len(citas),50):
        nombre=f'ListaNuevas{n//50:02}'
        datos=',\n'.join('  '+str(t) for t in citas[n:n+50])
        ruta=destino/(nombre+'.lean')
        ruta.write_text(f'''import AvisoPrevio
namespace {nombre}
open Salidas AvisoPrevio
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def lista : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
{datos}]
theorem datos : lista.all vale=true := by decide +kernel
theorem menores {{j d x y a b : Nat}} (e : (j,d,x,y,a,b) ∈ lista) :
    ∀ q, 0 < y+2^d*b*q ∧ y+2^d*b*q < x+2^j*a*q ∧
      iterar j (x+2^j*a*q) = iterar d (y+2^d*b*q) :=
  familia (List.all_eq_true.mp datos _ e)
#print axioms datos
#print axioms menores
end {nombre}
''',encoding='utf-8')
        informe=compilar(ruta,destino,entorno)
        assert 'does not depend on any axioms' in informe.splitlines()[1]
        print(informe,flush=True)
    ruta=destino/'TresDobles.lean'
    with ruta.open('w',encoding='utf-8') as f:
        print('''import DosCierres
open UnSigno DosCierres
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2048''',file=f)
        for (r,t),v in origenes.items():
            x=r+589824*t
            w=v['peso']
            assert not v['minimo'] and v['pD']<0
            p,q=w-1-v['pL'],w+1-v['pR']
            assert min(p,q)>=0
            print(f'''theorem doble{r} (q : Nat) : socio ({x}+2^389*q) :=
  dos (c:=3^{w-1}) (y:={v['yL']}) (d:={v['dL']}) (a:=3^{p})
      (t:={v['yR']}) (e:={v['dR']}) (b:=3^{q})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q
#print axioms doble{r}''',file=f)
    print(compilar(ruta,destino,entorno))
    print('Familias verificadas',len(citas),len(origenes))


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for c in ('destino','directas','arboles'):
        p.add_argument('--'+c,type=Path,required=True)
    verificar(p.parse_args())
