/- Los seis saltos por encima del segundo extremo y la séptima clase. -/
import RestosIzquierda
namespace SieteIzquierda
open Salidas Copa CribaIzquierda ExactaIzquierda RaicesGrafo FalloMenor

def Supera (k : Nat) := ∃ i, i≤19 ∧ 81*k+20<iterar i (9*k+2)

theorem pico {k n r : Nat} (h : k%2^n=r) (g : n≤19)
    (a : 81*2^n≤pendiente n r) (b : 81*r+20<termino n r) : Supera k := by
  have f : k=r+2^n*(k/2^n) := by rw [← h,Nat.mod_add_div]
  have s := Nat.mul_le_mul_right (k/2^n) a
  rw [Nat.mul_assoc] at s
  refine ⟨n,g,?_⟩
  conv => rhs; arg 2; lhs; rhs; rw [f]
  rw [trasladado]
  omega

theorem seis {k : Nat} (p : Seis k) : Supera k := by
  rcases p with h|h|h|h|h|h
  · exact pico (n:=6) (r:=21) h (by decide) (by decide +kernel) (by decide +kernel)
  · exact pico (n:=9) (r:=303) h (by decide) (by decide +kernel) (by decide +kernel)
  · exact pico (n:=11) (r:=682) h (by decide) (by decide +kernel) (by decide +kernel)
  · exact pico (n:=14) (r:=4247) h (by decide) (by decide +kernel) (by decide +kernel)
  · exact pico (n:=17) (r:=131070) h (by decide) (by decide +kernel) (by decide +kernel)
  · exact pico (n:=19) (r:=233015) h (by decide) (by decide +kernel) (by decide +kernel)

theorem parComun (t : Nat) :
    iterar 6 (9*(64*t+63)+2)=9*(81*t+80)+2 ∧
    iterar 6 (81*(64*t+63)+20)=9*(3*(81*t+80))+2 := by
  have x := trasladado 6 63 t
  rw [show termino 6 63=722 by decide,show pendiente 6 63=729 by decide] at x
  have y := TresUnos.trasladar 6 (81*63+20) (81*t)
  rw [show iterar 6 (81*63+20)=2162 by decide,show TresUnos.peso 6 (81*63+20)=3 by decide] at y
  constructor
  · rw [show 9*(64*t+63)+2=9*(63+2^6*t)+2 by omega,x]
    omega
  rw [show 81*(64*t+63)+20=81*63+20+2^6*(81*t) by omega,y]
  omega

theorem septima (t : Nat) :
    Bien (64*t+63) ↔ Junta (9*(81*t+80)+2) (9*(3*(81*t+80))+2) := by
  obtain ⟨a,b⟩ := parComun t
  have x := Triangulo.camino 6 a
  have y := Triangulo.camino 6 b
  exact ⟨fun h => TresUnos.trans (TresUnos.trans (SaltoTrece.vuelta x) h) y,
    fun h => TresUnos.trans (TresUnos.trans x h) (SaltoTrece.vuelta y)⟩

theorem alternativa {k H : Nat} (p : 0<k) (h : 20≤H)
    (c : ¬Contacto H k (9*k+2)) :
    k%9≠2 ∧ k%2^20 ∈ restos ∧ ((Seis k ∧ Supera k) ∨ k%64=63) := by
  have n : ¬Visita k 20 := by
    rintro ⟨l,i,a,b,w⟩
    exact c ⟨l,_,i,0,a,w,by omega,Nat.zero_le H,rfl⟩
  obtain ⟨a,b⟩ := (caracterizacion p).mp n
  exact ⟨a,b,(sinContacto p h c).imp (fun s => ⟨s,seis s⟩) id⟩

#print axioms seis
#print axioms parComun
#print axioms septima
#print axioms alternativa
end SieteIzquierda
