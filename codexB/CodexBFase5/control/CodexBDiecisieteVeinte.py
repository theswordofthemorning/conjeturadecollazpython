"""Codex B · R302. Genera y contrasta el certificado de nivel 12.

El cálculo de entrada sólo sugiere números. Lean comprueba todas las
filas, los pesos, las cotas y el paso al enunciado independiente.
"""
from hashlib import sha256
from pathlib import Path
import sys


def factores(p,q):
    D=2**24
    def peso(a,b):
        lo,hi=0,2*D
        f=D**q*a**p
        g=b**p
        while lo+1<hi:
            c=(lo+hi)//2
            if c**q*g<=f:
                lo=c
            else:
                hi=c
        return lo
    return (D,peso(1,4),peso(3,4),peso(3,2))


def construye(k,p,q,limite=90,semilla=2**20):
    D,A,B,E=factores(p,q)
    t=3**(k-2)
    n=3*t
    v=[semilla]*n
    for paso in range(limite):
        z=list(map(min,zip(v,v[t:],v[2*t:])))
        w=[0]*n
        for i in range(t):
            w[3*i]=(A*v[(12*i+2)%n]+B*z[(4*i)%t])//D
            w[3*i+1]=A*v[(12*i+6)%n]//D
            w[3*i+2]=(A*v[(12*i+10)%n]+E*z[(2*i+1)%t])//D
        if min(v)>0 and all(b>=a for a,b in zip(v,w)):
            return v,paso
        v=w
    raise ArithmeticError("No se encontró el certificado")


def empaqueta(v,largo=729):
    bits=max(v).bit_length()
    n=len(v)
    if n%largo:
        raise ArithmeticError('Paquete incompleto')
    trozos=[]
    for i in range(0,n,largo):
        c=0
        for a in reversed(v[i:i+largo]):
            c=(c<<bits)+a
        trozos.append(hex(c))
    def select(i,j,d=1):
        if i+1==j:
            return trozos[i]
        m=(i+j)//2
        return f"if i < {m} then\n"+'  '*(d+1)+select(i,m,d+1)+"\n"+'  '*d+"else "+select(m,j,d)
    return ("def paquete (i : ℕ) : ℕ :=\n  "+select(0,len(trozos))+
            f"\n\ndef v (j : ℕ) : ℕ := (paquete (j/{largo}) >>> ({bits}*(j%{largo})))%{2**bits}\n")


def repasa(v,p,q):
    """Compara por m=3j+2, sin los índices simplificados de construye."""
    D,A,B,E=factores(p,q)
    n=len(v)
    def lee(m):
        return v[(m%(3*n))//3]
    minimo=[None]*3
    for j,z in enumerate(v):
        m=3*j+2
        partida=A*lee(4*m)-D*z
        if m%9!=5:
            hija=(4*m-2)//3 if m%9==2 else (2*m-1)//3
            partida+=(B if m%9==2 else E)*min(lee(hija+i*n) for i in range(3))
        if partida<0 or z==0:
            raise ValueError('Fallo en la fila '+str(j))
        r=j%3
        if minimo[r] is None or partida<minimo[r][0]:
            minimo[r]=(partida,m)
    return minimo


def emite(v):
    p,q=17,20
    n=len(v)
    t=n//3
    K,L=max(v),min(v)
    D,A,B,E=factores(p,q)
    yield """import CodexBFilasPorBloques

/- Codex B · R302. Nivel 12. Generado por control/CodexBDiecisieteVeinte.py.
   Filas certificadas por trozos de 729 y unidas hasta el último índice. -/
namespace CodexBDiecisieteVeinte
open CodexBFilasPorBloques (fila Hecho parte junta comprueba)
open IndiceOnce.Conos (Finita Pesos)
open CodexBTamanoEnCadaFranja (Cota tabla)
open CodexBEncuentroDieciseis (viajero)
open CodexBLaPruebaQueFaltaEnUnaBanda (Ensayos equivale)
open CodexBLaHuellaDeOtraClase (HayPocas una_franja)
open IgualdadIdentitaria (Collatz)
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
"""
    yield empaqueta(v,729)
    yield f"def revisa := fila {t} {D} {A} {B} {E} {K} {L} v\n"
    for i in range(0,n,729):
        yield f"private theorem r{i} : Hecho revisa {i} {i+729} := parte revisa {i} 729 (by decide +kernel)"
    def concatena(a,b):
        if b==a+1:
            return "r"+str(729*a)
        mid=(a+b)//2
        return "(junta "+concatena(a,mid)+" "+concatena(mid,b)+")"
    yield f"""
theorem todo : Hecho revisa 0 {n} :=
  {concatena(0,n//729)}

theorem filas : Finita {t} {D} {A} {B} {E} {K} v ∧
    ∀ j, j < {n} → {L} ≤ v j :=
  comprueba (by decide) (by decide) (fun j h=>todo j (Nat.zero_le _) h)

theorem pesos : Pesos {p} {q} {D} {A} {B} {E} :=
  ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem cota : Cota {p} {q} {K} {L} :=
  tabla pesos filas.1 filas.2

theorem bandas {{M m : ℕ}} (c : 0<M) (u : 0<m) :
    Collatz ↔ HayPocas M m {p} {q} :=
  una_franja (by decide) cota (by decide) c u

theorem mapa {{M m a : ℕ}} (u : 0<m) (d : 589824∣M)
    (r : viajero a) (l : a<M) :
    Collatz ↔ Ensayos M a m {p} {q} :=
  equivale cota (by decide) (by decide) u d r l

end CodexBDiecisieteVeinte
#print axioms CodexBDiecisieteVeinte.todo
#print axioms CodexBDiecisieteVeinte.filas
#print axioms CodexBDiecisieteVeinte.pesos
#print axioms CodexBDiecisieteVeinte.cota
#print axioms CodexBDiecisieteVeinte.bandas
#print axioms CodexBDiecisieteVeinte.mapa"""


if __name__=="__main__":
    v,r=construye(12,17,20)
    fuente="\n".join(emite(v))+"\n"
    if sys.argv[1:]==["--genera"]:
        sys.stdout.write(fuente)
    elif len(sys.argv)==1:
        destino=Path(__file__).resolve().parents[1]/"cruces/CodexBDiecisieteVeinte.lean"
        if destino.read_bytes()!=fuente.encode():
            raise ValueError("El código Lean difiere del certificado generado")
        print("Exponente 17/20, nivel 12, iteraciones",r)
        print("Filas",len(v),"entre",min(v),"y",max(v))
        print("D, A, B, E:",*factores(17,20))
        for i,(margen,m) in enumerate(repasa(v,17,20)):
            print("Resto",3*i+2,"margen mínimo",margen,"en",m)
        print("SHA-256 de la fuente",sha256(fuente.encode()).hexdigest())
    else:
        raise SystemExit("Uso sin opciones o con --genera")
