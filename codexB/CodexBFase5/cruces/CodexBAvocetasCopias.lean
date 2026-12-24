import CodexBAvocetasExcepciones
import CodexBPendientesImpares
import CodexBRedDePlazo
import CodexBDelCocienteAUnaFilaDeViajeros

/- Codex B · R643 · Avocetas. Al duplicar todas las ramas sólo se puede adelantar una reunión si el extremo de una visita una copia de la otra. -/
namespace CodexBAvocetasCopias
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBEncuentroDieciseis (continua)
open CodexBDelCocienteAUnaFilaDeViajeros (dobles)
attribute [local irreducible] Salidas.T Salidas.iterar

def Visita (h x z : ℕ) := ∃ i≤h, iterar i x=z
def Anterior (r x z : ℕ) := ∃ k, 0<k ∧ k≤r ∧ 2^k*x=z

variable {i j r h H x y z : ℕ}

theorem amplia (b : Cita h x y) (e : h≤H) : Cita H x y := by
  obtain ⟨i,p,j,q,g⟩ := b
  exact ⟨i,p.trans e,j,q.trans e,g⟩

theorem puntas (h x y : ℕ) :
    Cita h x y ↔ Visita h x (iterar h y) ∨ Visita h y (iterar h x) := by
  constructor
  · rintro ⟨i,u,j,v,e⟩
    rcases le_total i j with a|a
    · exact Or.inl ⟨i+(h-j),by omega,by simpa only [Nat.add_sub_of_le v] using continua e (h-j)⟩
    exact Or.inr ⟨j+(h-i),by omega,by simpa only [Nat.add_sub_of_le u] using continua e.symm (h-i)⟩
  rintro (⟨i,u,e⟩|⟨j,v,e⟩)
  · exact ⟨i,u,h,le_rfl,e⟩
  exact ⟨h,le_rfl,j,v,e.symm⟩

theorem despues (r h x : ℕ) : iterar (r+h) (2^r*x) = iterar h x := by
  rw [sumar,(dobles ..).1]

theorem antes (g : i≤r) (x : ℕ) : iterar i (2^r*x) = 2^(r-i)*x := by
  rw [show 2^r*x=2^i*(2^(r-i)*x) by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le g]]
  exact (dobles ..).1

theorem visita (r h x z : ℕ) :
    Visita (r+h) (2^r*x) z ↔ Visita h x z ∨ Anterior r x z := by
  constructor
  · rintro ⟨i,p,t⟩
    rcases lt_or_ge i r with u|u
    · rw [antes u.le] at t
      exact Or.inr ⟨r-i,by omega,by omega,t⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
    exact Or.inl ⟨j,by omega,by rwa [despues] at t⟩
  rintro (⟨i,p,t⟩|⟨k,g,u,t⟩)
  · exact ⟨r+i,by omega,by rwa [despues]⟩
  exact ⟨r-k,by omega,by rw [antes (by omega),Nat.sub_sub_self u,t]⟩

theorem formula (r h x y : ℕ) :
    Cita (r+h) (2^r*x) (2^r*y) ↔
      Cita h x y ∨ Anterior r x (iterar h y) ∨ Anterior r y (iterar h x) := by
  rw [puntas,puntas,despues,despues,visita,visita]
  tauto

theorem conserva (t : Cita h x y) (r : ℕ) : Cita (r+h) (2^r*x) (2^r*y) :=
  (formula ..).mpr (Or.inl t)

theorem imposible (t : z<2*x) : ¬Anterior r x z := by
  rintro ⟨k,g,_,rfl⟩
  have u : 2≤2^k := Nat.le_self_pow g.ne' 2
  exact t.not_ge (Nat.mul_le_mul_right x u)

theorem igual (u : iterar h y<2*x) (v : iterar h x<2*y) (r : ℕ) :
    Cita (r+h) (2^r*x) (2^r*y) ↔ Cita h x y := by
  rw [formula, or_iff_left]
  exact not_or_intro (imposible u) (imposible v)

end CodexBAvocetasCopias
#print axioms CodexBAvocetasCopias.amplia
#print axioms CodexBAvocetasCopias.puntas
#print axioms CodexBAvocetasCopias.despues
#print axioms CodexBAvocetasCopias.antes
#print axioms CodexBAvocetasCopias.visita
#print axioms CodexBAvocetasCopias.formula
#print axioms CodexBAvocetasCopias.conserva
#print axioms CodexBAvocetasCopias.imposible
#print axioms CodexBAvocetasCopias.igual
