import Desnivel

/-!
  Presupuesto acotado respecto del número de impares una vez fijado
  el tamaño de los residuos. Una espera cuesta incluso en el empate.
  En un empate pequeño se usa el ensayo de fusión de Banthia.
-/
namespace TresPistas
open Fuse Fuse.Linear Fuse.Couple
noncomputable section
variable {s t x : ℝ} {p q : Pt} (h : Escala s t)

def bono (p q : Pt) := 1000000000*(2^trial*future p q)
def ahorro (p q : Pt) := 2^trial*(1-survive trial p q)
def fondo (s t x : ℝ) (p q : Pt) := resguardo s t p q + tam s x p q + bono p q
def pago (s x : ℝ) (p q : Pt) := s^gap p q*(1+0.01*size x p q)

theorem bono_paso (hd : p≠q) :
    bono (adv 0 p) (adv 0 q) + bono (adv 1 p) (adv 1 q) +
      2000000000*ahorro p q = 2*bono p q := by
  unfold bono ahorro
  linarith only [congrArg (fun z : ℝ => (2:ℝ)^trial*z) (future_step hd)]

theorem ahorro_pos (p q : Pt) : 0 ≤ ahorro p q :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (survive_le trial p q))

include h

theorem fondo_pos (x : ℝ) (p q : Pt) : 0 ≤ fondo s t x p q := by
  have hs := (rango h).1
  exact add_nonneg (add_nonneg (resguardo_pos h p q)
    (mul_nonneg (pow_nonneg hs.le _) (size_nonneg x p q)))
    (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (by norm_num) _) (future_nonneg p q)))

set_option maxHeartbeats 1500000 in
theorem resguardo_baja (hg : 0 < gap p q) :
    resguardo s t (adv 0 p) (adv 0 q) + resguardo s t (adv 1 p) (adv 1 q) +
      10*s^gap p q ≤ 2*resguardo s t p q := by
  let i := gap p q
  have e : (gap (adv 0 p) (adv 0 q) = i ∧ gap (adv 1 p) (adv 1 q) = i) ∨
      (gap (adv 0 p) (adv 0 q) = i-1 ∧ gap (adv 1 p) (adv 1 q) = i+1) ∨
      (gap (adv 1 p) (adv 1 q) = i-1 ∧ gap (adv 0 p) (adv 0 q) = i+1) := by
    exact dos_hijos hg
  obtain ⟨hs,hst,ht,hu,hv⟩ := rango h
  rcases e with ⟨h1,h2⟩|e
  · have he := Parejas.espera hg h1 h2
    have hc : (clock (adv 0 p) (adv 0 q):ℝ) + clock (adv 1 p) (adv 1 q) + 2 ≤
        2 * (clock p q:ℝ) := by exact_mod_cast he
    unfold resguardo tiempo
    rw [h1,h2]
    dsimp only [i]
    linarith only [mul_le_mul_of_nonneg_left hc (pow_nonneg hs.le (gap p q)),
      pow_nonneg hs.le (gap p q)]
  obtain ⟨k,hk⟩ : ∃ k, i=k+1 := ⟨i-1,by unfold i; omega⟩
  have a := limita h (adv 0 p) (adv 0 q)
  have b := limita h (adv 1 p) (adv 1 q)
  have c := curvo h k
  have d : s^(gap p q) ≤ t^k := (pow_le_pow_left₀ hs.le hst _).trans
    (pow_le_pow_of_le_one ht.le hv (by unfold i at hk; omega))
  have e2 : t^(k+2) ≤ t^k := pow_le_pow_of_le_one ht.le hv (by omega)
  have h3 : 0 ≤ tiempo s p q := by unfold tiempo; positivity
  unfold resguardo
  have g : gap p q=k+1 := hk
  rw [g] at d ⊢
  rw [hk,Nat.add_sub_cancel_right] at e
  rcases e with ⟨h1,h2⟩|⟨h2,h1⟩ <;>
    rw [h1] at a <;> rw [h2] at b <;> rw [h1,h2] <;>
    linarith only [a,b,c,d,e2,h3,pow_nonneg ht.le k]

theorem en_cero (hg : gap p q=0) (b : ℕ) :
    resguardo s t (adv b p) (adv b q) ≤ 100008000 := by
  have a := limita h (adv b p) (adv b q)
  have c : gap (adv b p) (adv b q) ≤ 1 := (gap_step p q b).1.trans (by omega)
  obtain ⟨_,_,ht,_,hu⟩ := rango h
  have hb : t^gap (adv b p) (adv b q) ≤ 1 := pow_le_one₀ ht.le hu
  have hh : t ≤ t^gap (adv b p) (adv b q) := by
    simpa using pow_le_pow_of_le_one ht.le hu c
  unfold resguardo tope
  have ⟨u,v,_⟩ := h
  linarith only [a,hb,hh,u,v]

theorem cubre (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) :
    resguardo s t (adv 0 p) (adv 0 q) + resguardo s t (adv 1 p) (adv 1 q) +
      10*s^gap p q ≤ 2*resguardo s t p q + 2000000000*ahorro p q + 0.01*tam s x p q := by
  have hw := resguardo_pos h p q
  have ha := ahorro_pos p q
  have hn := size_nonneg x p q
  have hs := (rango h).1
  unfold tam
  rcases Nat.eq_zero_or_pos (gap p q) with hg|hg
  · rw [hg,pow_zero]
    have h0 := en_cero h hg 0
    have h1 := en_cero h hg 1
    by_cases b : size x p q ≤ 2^40
    · have ht : 1 ≤ ahorro p q := Parejas.rescate hp hq hg b
      linarith only [h0,h1,ht,hw,hn]
    linarith only [h0,h1,b,hw,ha]
  linarith only [resguardo_baja h hg,ha,mul_nonneg (pow_nonneg hs.le (gap p q)) hn]

theorem fondo_baja (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) (hd : p≠q) :
    fondo s t (root x 0) (adv 0 p) (adv 0 q) +
    fondo s t (root x 1) (adv 1 p) (adv 1 q) + 2*pago s x p q ≤ 2*fondo s t x p q := by
  have h1 := cubre h hp hq
  have h2 := costo_tam h hp hq
  have h3 := bono_paso hd
  unfold fondo pago
  unfold tam at h1 h2 ⊢
  have hs := pow_nonneg (rango h).1.le (gap p q)
  linarith only [h1,h2,h3,hs,mul_nonneg hs (size_nonneg x p q)]

end
#print axioms bono_paso
#print axioms resguardo_baja
#print axioms cubre
#print axioms fondo_baja
end TresPistas
