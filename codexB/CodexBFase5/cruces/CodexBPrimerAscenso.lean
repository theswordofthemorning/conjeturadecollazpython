import CodexBCalendariosDelArbol
import CodexBLongitudDelVector
import CodexBUnicaEnLaCapa

/- Codex B · Separar tres relojes. El primero se detiene en
   el primer par. El segundo, bajo el punto de partida. El
   tercero compara dos ramas en una V. -/
namespace CodexBPrimerAscenso
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBVisita (paso)
open CodexBImpulsoDelUltimo (racha)
attribute [local irreducible] T iterar peso
variable {x y n m i c j d : ℕ}
set_option maxHeartbeats 1800000

def Pico (x m : ℕ) :=
  (∀ i<m, iterar i x < iterar (i+1) x) ∧ iterar (m+1) x < iterar m x
def Alto (x n : ℕ) := ∀ i, 0 < i → i≤n → x ≤ iterar i x
def Primera (x n : ℕ) := 0<n ∧ Alto x (n-1) ∧ iterar n x<x

theorem solo (p : Pico x m) (q : Pico x n) : m=n := by
  rcases lt_trichotomy m n with t|t|t
  · exact False.elim (p.2.not_ge (q.1 _ t).le)
  · exact t
  exact False.elim (q.2.not_ge (p.1 _ t).le)

theorem aumento (p : x+1=2^m*c) (u : i<m) : iterar i x < iterar (i+1) x := by
  have v := (racha (show 2^m∣x+1 from ⟨_,p⟩)
    (show i+1≤m by omega)).2
  rw [Cota.sumaPeso,(racha ⟨c,p⟩ u.le).2,peso,peso] at v
  rw [paso,T,ite_eq_right (by omega : iterar i x%2≠0)];omega

theorem sube (p : x+1=2^m*c) (o : c%2=1) (v : 0<x) :
    Pico x m ∧ iterar m x+1=3^m*c ∧ peso m x=m := by
  have h := ImparesSocio.racha p
  have l := CodexBCopiasEnProgresion.positivo v m
  have e : iterar m x%2=0 := by
    have g : (3^m*c)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod];simp [o]
    omega
  refine ⟨⟨fun _ t=>aumento p t,?_⟩,h,(racha ⟨c,p⟩ le_rfl).2⟩
  rw [paso,T,ite_eq_left e];omega

theorem corta (p : Pico x m) : Alto x m := by
  intro i a t
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i=0
    · subst i;have e := (p.1 0 t).le;rw [iterar] at e;exact e
    exact (ih (by omega) (by omega)).trans (p.1 i t).le

theorem unica (p : Primera x i) (q : Primera x j) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim (p.2.2.not_ge (q.2.1 i p.1 (by omega)))
  · exact l
  exact False.elim (q.2.2.not_ge (p.2.1 j q.1 (by omega)))

theorem sigues (h : Alto x n) (p : x ≤ iterar (n+1) x) : Alto x (n+1) := by
  intro i u v
  rcases eq_or_lt_of_le v with e|e
  · rwa [e]
  exact h _ u (by omega)

theorem minimo (h : Alto x m) (_q : m≤n) (u : x ≤ iterar n x)
    (b : ∀ i, m ≤ i → i≤n → iterar n x ≤ iterar i x) : Alto x n := by
  intro i t l
  rcases le_total i m with v|v
  · exact h _ t v
  exact u.trans (b i v l)

end CodexBPrimerAscenso
#print axioms CodexBPrimerAscenso.solo
#print axioms CodexBPrimerAscenso.aumento
#print axioms CodexBPrimerAscenso.sube
#print axioms CodexBPrimerAscenso.corta
#print axioms CodexBPrimerAscenso.unica
#print axioms CodexBPrimerAscenso.sigues
#print axioms CodexBPrimerAscenso.minimo
