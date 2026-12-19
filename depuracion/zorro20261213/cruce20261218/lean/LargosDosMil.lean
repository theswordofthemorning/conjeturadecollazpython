import DosMilCifras
import CriterioCamaleonas

/- Cada posición posible del bloque, con los dos extremos incluidos. -/
namespace Baile.Larga
open Salidas Camaleonas
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def limpia (d x : Nat) : Bool :=
  if x%2^d+136<2^d then true else fases.all (fun g => (x+g)%2^d != 0)

def sin (d : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | k+1,x => limpia d x && sin d k (T x)

theorem una {d x : Nat} (h : limpia d x=true) (g : Nat) (hg : g∈fases) :
    ¬ 2^d ∣ x+g := by
  unfold limpia at h
  split at h
  · have hb : ∀ g∈fases, 0<g ∧ g≤136 := by decide +kernel
    obtain ⟨ha,hb⟩ := hb g hg
    intro hi
    have he := Nat.dvd_iff_mod_eq_zero.mp hi
    rw [←Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : x%2^d+g<2^d)] at he
    omega
  have he := List.all_eq_true.mp h g hg
  simpa [Nat.dvd_iff_mod_eq_zero] using he

theorem ver {d k x : Nat} (h : sin d k x=true) (i : Nat) (hi : i<k) :
    ∀ g∈fases, ¬ 2^d ∣ iterar i x+g := by
  induction k generalizing x i with
  | zero => omega
  | succ k ih =>
    rw [sin,Bool.and_eq_true] at h
    obtain ⟨ha,hb⟩ := h
    cases i with
    | zero => exact una ha
    | succ i => exact ih hb i (by omega)

theorem tablaA : sin 16 8196 a=true := by decide +kernel
theorem tablaB : sin 22 8190 b=true := by decide +kernel

theorem lograA : 2^15 ∣ iterar 7222 a+41 := by decide +kernel
theorem lograB : 2^21 ∣ iterar 5209 b+5 := by decide +kernel

#print axioms una
#print axioms ver
#print axioms tablaA
#print axioms tablaB
#print axioms lograA
#print axioms lograB
end Baile.Larga
