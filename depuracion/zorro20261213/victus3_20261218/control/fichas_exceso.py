"""Traslada los testigos de digito.cpp a comprobaciones del núcleo de Lean."""
from argparse import ArgumentParser
import csv
from pathlib import Path


def preparar(fuente, destino, casos):
    with fuente.open() as f:
        filas=csv.reader(f)
        assert next(filas)==["a","q","lado","t","n","m","j","sitio"]
        valores=[tuple(map(int,fila)) for fila in filas]
    assert len(valores)==len({(a,q,t) for a,q,s,t,*_ in valores})==casos
    assert all(len(v)==8 and min(v)>=0 for v in valores)
    with destino.open("w") as s:
        s.write("""import Exceso
namespace FichasExceso
open Salidas IgualdadIdentitaria Exceso
set_option maxHeartbeats 10000000
set_option maxRecDepth 14000

""")
        nombres=[]
        for k in range(0,len(valores),32):
            nombre="parte"+str(k)
            nombres.append(nombre)
            s.write(f"def {nombre} : List Fila := [\n  ")
            s.write(",\n  ".join(map(str,valores[k:k+32])))
            s.write("]\n")
            s.write(f"theorem {nombre}_ok : {nombre}.all bien=true := by decide +kernel\n\n")
        s.write("def datos : List Fila := "+" ++ ".join(nombres)+"\n")
        s.write("theorem datos_ok : datos.all bien=true := by\n")
        s.write("  unfold datos\n  simp only [List.all_append, Bool.true_and, ")
        s.write(", ".join(n+"_ok" for n in nombres))
        s.write("]\n\n")
        s.write("""theorem retirar {a q s t n m j v : Nat} (h : (a,q,s,t,n,m,j,v) ∈ datos) (u : Nat) :
    let p := a+589824*(t+3^q*u)
    ∃ l, 0<l ∧ l<p ∧ Identicos p l :=
  retiro_parcial (List.all_eq_true.mp datos_ok _ h) u

#print axioms datos_ok
#print axioms retirar
end FichasExceso
""")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Activar los controles")
    p=ArgumentParser()
    p.add_argument("--fuente",required=True,type=Path)
    p.add_argument("--destino",required=True,type=Path)
    p.add_argument("--casos",required=True,type=int)
    preparar(**vars(p.parse_args()))
