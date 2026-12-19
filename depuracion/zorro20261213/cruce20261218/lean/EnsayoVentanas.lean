import VentanasPagadas
import PatronComun

/-!
  De un test local en n bits a todos los tramos, más allá del primer
  prefijo binario. No se supone independencia entre ventanas.
-/
namespace Baile.Ruta
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve Ritmo Auditoria Salidas
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y z h H : ℕ} {ε u v : ℝ} {S : Finset ℕ}

variable {M : Medida} {C : ℝ}

theorem uniforme (hc : 0≤C) (Q : ℕ → ℕ → ℕ → Prop)
    (hp : ∀ h n, 0<n → Ley n (Q h n) (C/2^(16*h)))
    (hq : ∀ h n x, 0<n → 9*radio h n < M.valor x n → Q h n x) :
    M.Ensayo C := by
  refine ⟨hc,?_⟩
  intro h b
  have hs (p : ℕ × ℕ) (hr : p∈intervalos b) :
      Ley b (fun x => Q h p.2 (iterar p.1 x)) (C/2^(16*h)) :=
    (hp h _ (entrada.mp hr).1).mueve (entrada.mp hr).2
  have hv := Baile.union (intervalos b) hs
  have he : (#(intervalos b):ℝ)*(C/2^(16*h)) ≤ Medida.tarifa C h b := by
    have ht : (#(intervalos b):ℝ)≤((b:ℝ)+1)^2 := by exact_mod_cast tamanos b
    apply (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ C/2^(16*h))).trans
    unfold Medida.tarifa
    exact le_of_eq (by ring)
  refine ⟨_,hv.sube he,?_⟩
  intro z hz hn
  unfold Medida.Ajuste at hn
  push Not at hn
  obtain ⟨a,n,hh,hn⟩ := hn
  have ht : 0<n := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0] at hn
    have := (M.acotada (advance z a) 0)
    simp [radio] at hn this
    linarith
  refine ⟨(a,n),entrada.mpr ⟨ht,by simpa only [←hz] using hh⟩,?_⟩
  exact hq _ _ _ ht (by rwa [←RelojesLibres.recorrido])

theorem cobro_exp (h : ℕ) {t : ℝ} (ht : t≤ -16*((h:ℝ)+1)) :
    Real.exp t ≤ 1/(2:ℝ)^(16*h) := by
  have hl : t ≤ -(((16*h:ℕ):ℝ)*Real.log 2) := by
    push_cast
    have ho := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) h)
    linarith only [ho,ht,Nat.cast_nonneg (α:=ℝ) h]
  exact (Real.exp_le_exp.mpr hl).trans_eq
    (by rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div])

theorem juego {α : Type} (J : Juego α) (s : α) (h : ℕ) (hn : 0<n) :
    Ley n (fun x => 6*radio h n ≤ |J.saldo s n x|) (2/2^(16*h)) := by
  refine ⟨fun i x => by dsimp only;rw [J.periodico],?_⟩
  let e := 6*radio h n / n
  have he : 6*radio h n=(n:ℝ)*e := (mul_div_cancel₀ _ (by positivity)).symm
  have ha : e^2 * n = 36*((h:ℝ)+1) := by
    unfold e radio
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [he]
  apply (J.controla s n (show 0≤e by unfold e radio; positivity)).trans
  rw [←mul_one_div]
  exact mul_le_mul_of_nonneg_left (cobro_exp h
    (by linarith only [ha,Nat.cast_nonneg (α:=ℝ) h])) (by norm_num)

theorem por_juego {α : Type} (J : Juego α) (s : α)
    (hc : ∀ x n, 0<n → M.valor x n ≤ |J.saldo s n x|+2) : M.Ensayo 2 := by
  apply uniforme (by norm_num) (fun h n x => 6*radio h n ≤ |J.saldo s n x|)
    (fun h _ hn => juego J s h hn)
  intro h n x hn he
  linarith only [radio_uno h hn,he,hc x n hn]

#print axioms uniforme
#print axioms cobro_exp
#print axioms juego
#print axioms por_juego
end
end Baile.Ruta
