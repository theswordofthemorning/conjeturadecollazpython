/- Una barrera multiplicativa controla también el término aditivo.
   Dos divisiones finales dan una caída estricta. -/
import AisladosDiadicos
namespace DosParesFinales
open Salidas PalabrasExcursion DemoraDiadica
variable {h x k M : Nat}

def Firme (h x : Nat) := ∀ i, i≤h → 2^i≤3^(cuenta i x)
def Primera (x k : Nat) := iterar k x<x ∧ ∀ i, i<k → x≤iterar i x

theorem inicio (a : Firme h x) : Tarda h x := by
  apply basta
  apply BarreraInferior.criterio.mpr
  intro i u
  simpa [BarreraInferior.estricta] using a i u

theorem correccion (a : Firme h x) :
    2^h*iterar h x ≤ 3^(cuenta h x)*(x+h) := by
  induction h with
  | zero => simp [cuenta,iterar]
  | succ h ih =>
    have b := ih (fun i t => a i (by omega))
    have c := a h (by omega)
    rw [BalanceImpares.anadir,Nat.pow_add 3,Nat.pow_succ,Nat.mul_assoc (2^h),sumar h 1]
    change 2^h*(2*T (iterar h x)) ≤ _
    by_cases e : iterar h x%2=0
    · have v : 2*T (iterar h x)=iterar h x := by unfold T; split <;> omega
      rw [e,v,Nat.pow_zero,Nat.mul_one]
      exact Nat.le_trans b (Nat.mul_le_mul_left _ (by omega))
    have v : 2*T (iterar h x)=3*iterar h x+1 := by unfold T; split <;> omega
    rw [show iterar h x%2=1 by omega,v,Nat.pow_one,Nat.mul_add,Nat.mul_one,
      Nat.mul_left_comm _ 3,Nat.mul_comm _ 3,Nat.mul_assoc 3 (3^_),
      show x+h.succ=x+h+1 by omega,Nat.mul_add (3^_),Nat.mul_one]
    rw [Nat.mul_add 3]
    exact Nat.add_le_add (Nat.mul_le_mul_left 3 b)
      (Nat.le_trans c (Nat.le_mul_of_pos_left _ (by decide)))

theorem dos (a : Firme h x) (b : 3^(cuenta h x)≤3*2^h)
    (p : 4 ∣ iterar h x) (g : 3*h<x) : iterar (h+2) x<x := by
  have s : 2^h*iterar h x<2^h*(4*x) := by
    calc
      _ ≤ _ := correccion a
      _ ≤ _ := Nat.mul_le_mul_right _ b
      _ = 2^h*(3*(x+h)) := by ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
  have := Nat.lt_of_mul_lt_mul_left s
  obtain ⟨v,e⟩ := p
  rw [sumar h 2,e]
  change T (T (4*v))<x
  unfold T; split <;> split <;> omega

theorem primera (a : Firme h x) (b : 3^(cuenta h x)≤3*2^h)
    (p : 4 ∣ iterar h x) (g : 3*h<x) : Primera x (h+1) ∨ Primera x (h+2) := by
  have v := inicio a
  by_cases e : iterar (h+1) x<x
  · exact Or.inl ⟨e,fun i u => v i (by omega)⟩
  refine Or.inr ⟨dos a b p g,?_⟩
  intro i u
  by_cases w : i=h+1
  · subst i; omega
  exact v i (by omega)

theorem pico (g : 3*M<4*x)
    {u : Nat} (r : 4*2^k*u≤3*3^(cuenta k x)) : M*u≤iterar k x := by
  have e := Nat.mul_le_mul_right x r
  have f := Nat.mul_le_mul_right (2^k*u) (Nat.le_of_lt g)
  have t : 3*(2^k*(M*u)) ≤ 3*(3^(cuenta k x)*x) := by
    calc
      _ = 3*M*(2^k*u) := by ac_rfl
      _ ≤ _ := f
      _ = 4*2^k*u*x := by ac_rfl
      _ ≤ _ := e
      _ = _ := by ac_rfl
  have := Nat.le_of_mul_le_mul_left t (by decide)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans this (CapasPrefijos.multiplicador k x))
    (Nat.pow_pos (by decide))

end DosParesFinales
#print axioms DosParesFinales.inicio
#print axioms DosParesFinales.correccion
#print axioms DosParesFinales.dos
#print axioms DosParesFinales.primera
#print axioms DosParesFinales.pico
