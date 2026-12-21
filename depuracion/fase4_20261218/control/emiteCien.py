"""Verificación por núcleo de los centros para B=100. Emitir a salida estándar."""
from argparse import ArgumentParser


def cadena(trozos):
    if len(trozos)==1:
        return trozos[0]
    mitad=len(trozos)//2
    return f"(une {cadena(trozos[:mitad])} {cadena(trozos[mitad:])})"


def emite(paso):
    print("""import CompruebaCentro

/- Generado por control/emiteCien.py. Sólo se suministran los límites
   de cada bloque. El núcleo recorre los candidatos de peso y de signo. -/
namespace ImparesSocio
set_option maxRecDepth 8000
set_option maxHeartbeats 0

private theorem hasta : sinCentro 100 166 true = true := by decide +kernel
""")
    for L in range(166,174):
        n=2**L//3**100+1
        nombres=[]
        for i in range(0,n,paso):
            nombre=f"bloque{L}_{i}"
            nombres.append(nombre)
            print(f"private theorem {nombre} : Trozo 100 {L} {i} {min(i+paso,n)} :=")
            print("  trozo (by decide +kernel)")
        print(f"private theorem linea{L} : Trozo 100 {L} 0 {n} :=")
        print("  "+cadena(nombres)+"\n")
    print("""theorem cien {H L r s : ℕ} (h : Centro 100 H L r s) : 174 ≤ L := by
  have d := sinCentro_ok (s:=s) true hasta (reducir h)
  by_contra! g
  interval_cases L""")
    for L in range(166,174):
        print(f"  · exact completa linea{L} (by decide) h")
    print("""
theorem optimo_cien {H P : ℕ} (hH : 0 < H) : Posible 100 H P ↔ 201 ≤ P := by
  constructor
  · rintro ⟨L,r,s,c,h,g⟩
    exact presupuesto (d:=26) (cien c) h g (by decide +kernel)
  · intro h
    have c : Centro 100 1 174 13255 1 := by unfold Centro; decide +kernel
    exact prolongar (desplaza c hH) (d:=201) (by decide +kernel) (by decide) h

end ImparesSocio
#print axioms ImparesSocio.cien
#print axioms ImparesSocio.optimo_cien""")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--paso",type=int,required=True)
    paso=p.parse_args().paso
    assert 1<=paso<=1024
    emite(paso)
