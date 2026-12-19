import CorteInverso

/-!
  Se empieza en cualquier entero de dígito 2. La banda de error acota
  el número total de divisiones incluso si se encadenan ramas principales.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 30000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}

theorem construir (hv : Etiquetas v) (p : Plan D K H L)
    (h : Nodo u D H x r e v m A) (hn : 2*D+L ≤ n+e) :
    Cortado u D K L x r e m := by
  induction n using Nat.strong_induction_on generalizing x r e m A with
  | h n ih =>
    by_cases hs : D-r=0 ∨ (2:ℝ)^K*m≤1
    · exact terminal p h hs
    push Not at hs
    have hx := h.tramo.digito
    have hd : r<D := by omega
    have avanzar {z k j : ℕ} {w : ℝ} (hr : Rama x z j k) (hz : z%3=2) (hj : r+j≤D)
        (hc : Carga v z w (avanza j k A)) :
        Cortado u D K L z (r+j) (e+k) w := by
      have hijo := h.sigue p hv hs.2.le hj hr hz hc
      have hb := (hijo.final p).tiempo
      have he := hr.paso
      exact ih (n-k) (by omega) hijo (by omega)
    have he := eje (show 0<x by omega)
    have hx4 : 4*x%3=2 := by omega
    rcases divide hv.1 hx h.masa with hc|⟨y,k,q,hy,hr,hq,hq',hc,ht⟩
    · obtain ⟨S,hl,hb⟩ := avanzar he hx4 h.cupo hc
      exact ⟨S,hl.antes he,hb⟩
    exact agrega hd h.masa.vivo hq hq' he hr (avanzar he hx4 h.cupo hc)
      (avanzar hr hy hd ht)

theorem empieza (hv : Etiquetas v) (hu : u%3=2) (p : Plan D K H L) :
    Cortado u D K L u 0 0 1 := by
  have hi : (1:ℝ) ≤ raw v u := by exact_mod_cast hv.2.1 _ hu
  refine construir hv p (A:=1) (n:=2*D+L) ?_ le_rfl
  refine ⟨raiz hu,⟨one_pos,le_rfl,le_rfl,?_⟩,?_,Nat.zero_le _⟩
  · rw [one_pow,one_pow,one_mul]
    exact one_le_pow₀ hi
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

theorem inicial (K D : ℕ) :
    0.0285 * D - K * Real.log 2 = budget (2^K) D 1 := by
  rw [budget,Nat.cast_pow,Nat.cast_ofNat,mul_one,mul_one,one_mul,Real.log_pow]

theorem poblacion {S : Finset Ficha}
    (ht : budget (2^K) D 1 ≤ S.card * precio D K)
    (hd : (1+0.0285*(D:ℝ)) ≤ 2^a * (0.0285*D - K*Real.log 2)) (he : n+a≤K) :
    2^n ≤ S.card := by
  rw [← inicial,precio,←mul_div_assoc,le_div_iff₀ (by positivity)] at ht
  have hp : (0:ℝ) < 1 + 0.0285*D := by positivity
  have hb : (2:ℝ)^K ≤ 2^a * S.card := by
    apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ 2^a*(0.0285*D-K*Real.log 2)*2^K := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = 2^a*((0.0285*D-K*Real.log 2)*2^K) := mul_assoc _ _ _
      _ ≤ 2^a*(S.card*(1+0.0285*(D:ℝ))) := by gcongr
      _ = _ := by ring
  have hh : 2^K ≤ 2^a * S.card := by exact_mod_cast hb
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos a)
  rw [←pow_add,Nat.add_comm]
  exact (Nat.pow_le_pow_right (by decide) he).trans hh

theorem hojas (hv : Etiquetas v) (hu : u%3=2) :
    ∃ S, Lote u (2^19000) 420000 u 0 S ∧ 2^17040 ≤ S.card := by
  have plan : Plan 420000 17050 18950 19000 := ⟨by decide,by decide +kernel⟩
  obtain ⟨S,h,hs⟩ := empieza hv hu plan
  refine ⟨S,h,poblacion (D:=420000) (a:=10) hs ?_ (by decide)⟩
  push_cast
  linarith only [Real.log_two_lt_d9]

#print axioms construir
#print axioms empieza
#print axioms hojas
end
end Ratón.Tronco
