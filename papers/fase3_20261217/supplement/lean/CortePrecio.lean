/- Las tres primeras fórmulas son exactamente los precios relativos < 23/13.
   La tercera queda estrictamente entre 27/16 y 17/10. -/
import TercerPrecio
namespace CortePrecio
open VecinasPrefijo TerminalesHuella MinimosTecho PrecioMinimo SaltoMinimo
open DosPrecios TercerPrecio
variable {n k m : Nat}

def Caso (n m : Nat) :=
  (Terminal (18*n+13) ∧ m=18*n+13) ∨
  (¬Terminal (18*n+13) ∧ Buena n ∧ m=16*n+11) ∨
  (¬Terminal (18*n+13) ∧ ∃ k, 9*k+1=8*n ∧ Buena k ∧ m=16*k+11)

theorem entra (h : Caso n m) : Pierde (24*n+16) m ∧ 10*(24*n+17)<17*m := by
  rcases h with ⟨t,rfl⟩|⟨t,u,rfl⟩|⟨t,k,e,u,rfl⟩
  · exact ⟨derecha t,by omega⟩
  · exact ⟨izquierda t u,by omega⟩
  · exact ⟨(tercera t e u).1,by omega⟩

theorem fuera (p : Pierde (24*n+16) m) (h : ¬Caso n m) :
    4*m≤54*n+40 ∧ 23*m≤13*(24*n+17) := by
  have t : ¬Terminal (18*n+13) := fun v =>
    h (Or.inl ⟨v,PrecioMinimo.unico p (derecha v)⟩)
  have u : ¬Buena n := fun v =>
    h (Or.inr (Or.inl ⟨t,v,PrecioMinimo.unico p (izquierda t v)⟩))
  have g : ¬Puente n := by
    rintro ⟨k,e,v⟩
    exact h (Or.inr (Or.inr ⟨t,k,e,v,PrecioMinimo.unico p (tercera t e v).1⟩))
  have v := TercerPrecio.resto t u g p
  have z := p.1.1
  have o := (clase (by omega : 0<m)).mp (MinimosTecho.terminal p.1)
  unfold Buena at u
  exact ⟨v,by omega⟩

theorem corte : Caso n m ↔ Pierde (24*n+16) m ∧ 13*(24*n+17)<23*m := by
  constructor
  · intro h
    obtain ⟨p,e⟩ := entra h
    exact ⟨p,by omega⟩
  rintro ⟨p,h⟩
  exact Classical.byContradiction fun g => Nat.not_le.mpr h (fuera p g).2

end CortePrecio
#print axioms CortePrecio.entra
#print axioms CortePrecio.fuera
#print axioms CortePrecio.corte
