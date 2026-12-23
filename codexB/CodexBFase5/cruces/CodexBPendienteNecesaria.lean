import CodexBDeCualquierPadreACualquiera

/- Codex B · Para un cruce de peso 18, la no bajada hasta 27
   implica una pendiente estricta en cada prefijo. -/
namespace CodexBPendienteNecesaria
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (bueno)
open CodexBEncuentroDieciseis (viajero en)
open CodexBDieciochoImpares (inicio)
open CodexBDeCualquierPadreACualquiera (Cruce)
set_option maxHeartbeats 100000000
set_option maxRecDepth 60000
variable {a b d y x i : ℕ}

def pequena (y : ℕ) := decide (4000≤y) || (List.range 10).all fun n=>
  decide (y < iterar (17+n) y → 2^(17+n)<3^peso (17+n) y)

def grande (i : ℕ) := (List.range 27).all fun w=>
  decide (3^w≤2^i → 3^w*(4000+2^(i-w)) < 2^i*4000)

theorem cota : (List.range 10).all (fun n=>grande (17+n))=true := by decide +kernel
theorem corta : QuinceMenos.pendientes.all pequena=true := by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem intermedia (h : viajero y) (p : 17 ≤ i) (q : i≤26) (v : y < iterar i y) :
    2^i<3^peso i y := by
  have m := List.mem_range.mpr (show i-17<10 by omega)
  by_cases f : y<4000
  · have r : y∈QuinceMenos.pendientes := by
      rwa [viajero,Nat.mod_eq_of_lt (by omega : y<589824)] at h
    have e := List.all_eq_true.mp corta _ r
    simp only [pequena,decide_eq_false (not_le.mpr f),Bool.false_or] at e
    have z := List.all_eq_true.mp e _ m
    rw [Nat.add_sub_of_le p,decide_eq_true_eq] at z
    exact z v
  by_contra! z
  have k := List.all_eq_true.mp cota _ m
  rw [Nat.add_sub_of_le p] at k
  have a := List.all_eq_true.mp k (peso i y) (List.mem_range.mpr
    (lt_of_le_of_lt (CodexBTrazo.cota i y) (by omega)))
  have g := of_decide_eq_true a z
  have b := Nat.mul_le_mul_right (y-4000) z
  rw [Nat.mul_sub,Nat.mul_sub] at b
  have e := Nat.mul_le_mul_left (3^peso i y) (le_of_not_gt f)
  have t := Nat.mul_le_mul_left (2^i) (le_of_not_gt f)
  have u := (Nat.mul_le_mul_left (2^i) (show y ≤ iterar i y+1 by omega)).trans
    (RelojPar.altos i y)
  rw [mul_add] at u g
  omega

theorem todos (h : Cruce y x) (l : 0 < i) (b : i≤27) : 2^i<3^peso i y := by
  rcases le_or_gt i 16 with p|p
  · exact inicio (en h.mayor) l p
  rcases lt_or_eq_of_le b with q|rfl
  · exact intermedia h.mayor p (by omega) (h.sigue_alto i l (by omega))
  rw [h.impares];decide

theorem valida_iff : bueno d x a b=true ↔
    (∀ i, 0 < i → i≤d → b*2^i<a*3^peso i x) ∧ 2*b*2^d<a*3^peso d x := by
  refine ⟨CodexBArranque.valida,?_⟩
  induction d generalizing a b x with
  | zero => simp [bueno,peso]
  | succ d ih =>
    rintro ⟨c,e⟩
    rw [bueno,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · have g := c 1 (by decide) (by omega)
      rw [peso,peso,add_zero,pow_one,mul_comm b] at g
      exact g
    apply ih
    constructor
    · intro j m n
      have g := c (j+1) (by omega) (by omega)
      rwa [peso,pow_succ' 2,pow_add 3,←mul_assoc,←mul_assoc,mul_comm b 2] at g
    rwa [peso,pow_succ' 2 d,pow_add 3,←mul_assoc,←mul_assoc,
        mul_right_comm 2 b 2,mul_assoc 2 2 b] at e

end CodexBPendienteNecesaria
#print axioms CodexBPendienteNecesaria.intermedia
#print axioms CodexBPendienteNecesaria.todos
#print axioms CodexBPendienteNecesaria.valida_iff
