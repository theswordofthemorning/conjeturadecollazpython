/- Una consulta menor y el corte de un doceavo. -/
import TablaMenor

namespace ConsultasCortas
open Salidas Copa FalloMenor

theorem raiz {k l i : Nat} (h : Antes (9*k+2)) (a : l<k)
    (b : iterar i (81*l+20)=9*k+2) (c : Bajo (9*k+2) (9*l+2)) :
    Llega (9*k+2) := by
  rw [← b, avanza]
  exact (mismo_fin (h l (by omega))).mp (llega completa h c)

theorem enlace {k : Nat} (h : Antes (9*k+2)) (a : Llega (9*k+2))
    (b : Bajo (9*k+2) (81*k+20)) : Bien k := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := llega completa h b
  exact ⟨i,j,u.trans v.symm⟩

theorem cuatro (v : Nat) :
    iterar 3 (81*(8*v+1)+20)=9*(27*v+4)+2 ∧
    iterar 3 (9*(8*v+1)+2)=81*v+13 := by
  simp only [iterar]
  constructor
  · rw [paso (x:=81*(8*v+1)+20) (972*v+152) (by omega),
        paso (x:=972*v+152) (486*v+76) (by omega), paso (9*(27*v+4)+2) (by omega)]
  · rw [paso (x:=9*(8*v+1)+2) (108*v+17) (by omega),
        paso (x:=108*v+17) (162*v+26) (by omega), paso (81*v+13) (by omega)]

theorem siete (v : Nat) :
    iterar 4 (81*(16*v+4)+20)=9*(27*v+7)+2 ∧
    iterar 4 (9*(16*v+4)+2)=81*v+22 := by
  simp only [iterar]
  constructor
  · rw [paso (x:=81*(16*v+4)+20) (648*v+172) (by omega),
        paso (x:=648*v+172) (324*v+86) (by omega),
        paso (x:=324*v+86) (162*v+43) (by omega), paso (9*(27*v+7)+2) (by omega)]
  · rw [paso (x:=9*(16*v+4)+2) (72*v+19) (by omega),
        paso (x:=72*v+19) (108*v+29) (by omega),
        paso (x:=108*v+29) (162*v+44) (by omega), paso (81*v+22) (by omega)]

theorem quince (v : Nat) (h : Antes (9*(27*v+15)+2)) : Llega (9*(27*v+15)+2) := by
  apply raiz (l:=4*v+2) (i:=2) h (by omega)
  · simp only [iterar]
    rw [paso (x:=81*(4*v+2)+20) (162*v+91) (by omega), paso (9*(27*v+15)+2) (by omega)]
  · refine ⟨1, ?_⟩
    simp only [iterar]
    rw [paso (18*v+10) (by omega)]
    omega

theorem caso767 (u : Nat) (h : Antes (9*(216*u+85)+2)) : Llega (9*(216*u+85)+2) := by
  let v := 8*u+3
  have e : 216*u+85=27*v+4 := by omega
  rw [e] at h ⊢
  apply raiz (l:=8*v+1) h (by omega) (cuatro v).1
  refine ⟨3+3, ?_⟩
  rw [sumar,(cuatro v).2,show 81*v+13=2^3*(81*u+32) by omega,dobles]
  omega

#print axioms raiz
#print axioms enlace
#print axioms cuatro
#print axioms siete
#print axioms quince
#print axioms caso767
end ConsultasCortas
