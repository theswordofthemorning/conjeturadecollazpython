"""Codex B · R314. Escribe el certificado de separación y revisa sus tramos."""
from hashlib import sha256
from pathlib import Path
import sys


def inv_techo():
    K=11207
    M=4+5*K//2
    return K,M,pow(261*3**K,-1,1<<M)


def datos():
    K,M,t=inv_techo()
    cortes=[6,7,8,9,12,18,24,48,96,192,384,768,1536,3072,6144,K]
    return K,M,t,list(zip(cortes,[x-1 for x in cortes[1:]]))


def emite(ancho=128,prueba=False):
    K,M,t,I=datos()
    yield """import CodexBBloquesParaLaDistancia
import CodexBFilasPorBloques

/- Codex B · R314. Comprobación por el núcleo para k hasta 11207.
   Generado por control/CodexBMargenDeSeis.py. -/
namespace CodexBMargenDeSeis
open CodexBFilasPorBloques (Hecho parte junta)
open CodexBCertificarLaSeparacion (Inversa)
open CodexBBloquesParaLaDistancia (Intervalos Cubre pasada Aviso intervalo)
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 30000
"""
    yield f"def inverso : ℕ := {hex(t)}\n"
    yield f"def tramos : Intervalos := {I}\n"
    yield f"def verifica := pasada 6 {K} inverso tramos\n"
    yield f"theorem exacta : Inversa {K} inverso {M} := by decide +kernel\n"
    yield f"""theorem cubre : Cubre 6 {K} tramos := by
  intro r a b
  simp only [tramos,List.mem_cons,List.not_mem_nil,or_false]"""
    for i,j in I:
        yield f"  by_cases h{i} : r≤{j}"
        yield f"  · exact ⟨({i},{j}),by simp,by change {i}≤r;omega,h{i}⟩"
    yield "  omega\n"
    pasos=list(range(0,K,ancho))
    if prueba:
        pasos=pasos[:3]
    for i in pasos:
        m=min(K-i,ancho)
        yield f"private theorem r{i} : Hecho verifica {i} {i+m} := parte verifica {i} {m} (by decide +kernel)"
    def combina(i,j):
        if i+1==j:
            return "r"+str(pasos[i])
        h=(i+j)//2
        return "(junta "+combina(i,h)+" "+combina(h,j)+")"
    yield f"\ntheorem todo : Hecho verifica 0 {min(len(pasos)*ancho,K)} :=\n  {combina(0,len(pasos))}\n"
    if not prueba:
        yield f"""theorem vale : Aviso 6 {K} :=
  intervalo exacta (by decide) cubre (fun P h=>todo P (Nat.zero_le _) h)
"""
    yield """end CodexBMargenDeSeis
#print axioms CodexBMargenDeSeis.exacta
#print axioms CodexBMargenDeSeis.cubre
#print axioms CodexBMargenDeSeis.todo"""
    if not prueba:
        yield "#print axioms CodexBMargenDeSeis.vale"


def contraste():
    K,M,t,I=datos()
    if (261*3**K*t)%(1<<M)!=1:
        raise ValueError("Inversa")
    anterior=5
    print("Anchura máxima",K,"precisión binaria",M)
    for i,j in I:
        if not i==anterior+1 or i>j:
            raise ValueError("Falta un tramo de rachas")
        anterior=j
        lugares=[]
        for b,n in ((15,1),(312,4)):
            m=1<<(n+5*i//2)
            # Inversa local a peso cero. Avanzamos dividiendo por tres.
            u=(pow(261,-1,m)*b)%m
            menor=m
            for p in range(K-i):
                dist=min(u,m-u)
                if dist<menor:
                    menor=dist
                    lugar=p
                u=(u+m*((-u*(m%3))%3))//3
            if menor<1<<(j-5):
                raise ValueError("Margen insuficiente")
            lugares.append((lugar,menor.bit_length()))
        print("Rachas",i,j,"pesos",K-i,"primer peso y bits del mínimo para 15 y 312",*lugares)
    if anterior!=K-1:
        raise ValueError("Falta el final")


if __name__=="__main__":
    fuente="\n".join(emite())+"\n"
    if sys.argv[1:]==["--genera"]:
        sys.stdout.write(fuente)
    elif len(sys.argv)==1:
        archivo=Path(__file__).resolve().parents[1]/"cruces/CodexBMargenDeSeis.lean"
        if archivo.read_bytes()!=fuente.encode():
            raise ValueError("El certificado de Lean no coincide con el generado")
        contraste()
        print("SHA-256 de la fuente",sha256(fuente.encode()).hexdigest())
    else:
        raise SystemExit("Uso sin opciones o con --genera")
