/- Antes de (3m+1)/2, un terminal m sólo puede tener vecino
   (4m−1)/3. Salvo en la clase 4 módulo 9, ese vecino no conecta a más. -/
import RazonPrecio
namespace VecinoPrecio
open VecinasPrefijo TerminalesHuella MinimosTecho TechoTerminal
variable {m M x y : Nat}

def Dentro (m x : Nat) := x=m ∨ 3*x+1=4*m

def Margen (M m : Nat) :=
  2*M<3*m+1 ∧ (m%9≠4 ∨ 3*M+1<4*m)

theorem estable (t : Terminal m) (u : 1<m) (p : Margen M m)
    (v : x≤M) (b : Baja x y) : Dentro m x ↔ Dentro m y := by
  obtain ⟨e,g⟩ := p
  have o : m%2=1 := by
    have := (clase (by omega : 0<m)).mp t
    omega
  constructor
  · rintro (rfl|h)
    · exact False.elim (t _ b)
    rcases b with ⟨a,_⟩|⟨_,_,a⟩|⟨a,_⟩|⟨_,_,_,F,d,w⟩
    · omega
    · exact Or.inl (by omega)
    · omega
    have k : FinImpar x (2*m+1) :=
      ⟨1,(x+1)/2,by omega,by omega,by omega⟩
    have := TerminalesHuella.unico d k
    omega
  intro d
  unfold Dentro at *
  rcases b with b|b|b|b <;> omega

theorem conserva (t : Terminal m) (u : 1<m) (p : Margen M m)
    (e : Red M x y) : Dentro m x ↔ Dentro m y := by
  induction e with
  | base => exact Iff.rfl
  | baja _ v b => exact estable t u p v b
  | vuelta _ ih => exact ih.symm
  | unir _ _ ih ij => exact ih.trans ij

theorem menor (t : Terminal m) (u : 1<m) (p : Margen M m) (v : m≤M) :
    FlechaLocal.Menor M m m := by
  refine ⟨.base (by omega) v,fun y r => ?_⟩
  have a := (conserva t u p r).mp (Or.inl rfl)
  unfold Dentro at a
  omega

end VecinoPrecio
#print axioms VecinoPrecio.estable
#print axioms VecinoPrecio.conserva
#print axioms VecinoPrecio.menor
