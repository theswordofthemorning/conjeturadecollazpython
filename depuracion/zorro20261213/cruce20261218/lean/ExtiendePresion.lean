import PresionCuatro

/-!
  El octavo trit se conserva hasta después de la división. Su
  reducción a siete antes de construir el hijo no sería válida.
-/
namespace Rapidez
open Finset Ratón.Flexible
variable {a b c d e i j k r s t x y z n u v N L H K : ℕ}
local notation "U" => (10000000:ℕ)
local notation "W" => (1000000:ℕ)
local notation "A" => (24082246:ℕ)
local notation "B" => (17411012:ℕ)

theorem resto (h : x ≡ y [MOD 6561]) (c : ℕ) :
    valor x c=valor y c := by
  have hh : x%2187=y%2187 := h.of_dvd (by decide)
  rw [valor,valor,hh]

theorem hereda (hx : 0<x) (hy : 0<y) (h : x ≡ y [MOD 6561]) (c e : ℕ) :
    valida x c e=valida y c e ∧ cuota x c e=cuota y c e := by
  have hm : 2^e*x%6561=2^e*y%6561 := h.mul_left _
  have h9 : 2^e*x%9=2^e*y%9 := (h.mul_left _).of_dvd (by decide)
  have h1 := Nat.mul_pos (Nat.two_pow_pos e) hx
  have h2 := Nat.mul_pos (Nat.two_pow_pos e) hy
  have ht : hijo x e%2187=hijo y e%2187 := by
    unfold hijo
    omega
  exact ⟨by rw [valida,valida,h9],by rw [cuota,cuota,valor,valor,ht]⟩

theorem misma (hx : 0<x) (hy : 0<y) (h : x ≡ y [MOD 6561]) (c : ℕ) :
    hijos x c=hijos y c ∧
    (∑ e∈hijos x c, cuota x c e)=(∑ e∈hijos y c, cuota y c e) := by
  have he : hijos x c=hijos y c := filter_congr fun e _ => by rw [(hereda hx hy h c e).1]
  exact ⟨he,by rw [he];exact sum_congr rfl (fun e _ => (hereda hx hy h c e).2)⟩

def Pesos : Prop :=
  ∀ x c, ¬ 3 ∣ x → c≤7 → W ≤ 56*valor x c ∧ valor x c ≤ W ∧
    #(hijos x c)≤4 ∧ U*valor x c ≤ ∑ e∈hijos x c, cuota x c e

theorem pesos (h : ∀ c≤7, Tramo (verifica c) 0 6561) : Pesos := by
  intro x c hx hc
  have h0 : ¬ x%6561%3=0 := by omega
  have hh := h c hc (x%6561) (Nat.zero_le _) (Nat.mod_lt _ (by decide))
  simp only [verifica,Bool.or_eq_true,beq_iff_eq,h0,false_or,decide_eq_true_eq] at hh
  rw [cantidad,suma] at hh
  obtain ⟨he,hs⟩ := misma (by omega : 0<x%6561) (by omega : 0<x) (Nat.mod_modEq ..) c
  rw [←resto (Nat.mod_modEq x 6561),←hs,←he]
  exact hh

#print axioms resto
#print axioms hereda
#print axioms misma
#print axioms pesos
end Rapidez
