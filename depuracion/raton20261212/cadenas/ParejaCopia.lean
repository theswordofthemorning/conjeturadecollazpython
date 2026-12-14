/- Dos tramos seguidos. Si ambos copian a −1 se pueden concatenar
   exactamente. En los demás casos se usa al menos una cota de 2/3. -/
import AlturaCopia
namespace Camaleonas
open Salidas TresUnos CambiosFantasma Real

noncomputable def razonCopia : ℝ := 2*alfaCopia^2/3
noncomputable def baseCopia (x : ℕ) : ℝ := bitsCopia x+14

theorem razon_minima : 3/2≤razonCopia := by
  unfold razonCopia
  nlinarith [banda_copia.1]

theorem juntar_uno {x i j : ℕ} (hi : Sigue i x 1) (hj : Sigue j (iterar i x) 1) :
    Sigue (i+j) x 1 := by
  induction i generalizing x with
  | zero => simpa [iterar] using hj
  | succ i ih =>
    obtain ⟨hp,he⟩ := hi
    rw [Nat.succ_add,Sigue]
    exact ⟨hp,ih he hj⟩

theorem pareja_copia {x i j a b : ℕ} (hx : 0<x)
    (ha : a∈fases) (hb : b∈fases) (hi : Sigue i x a) (hj : Sigue j (iterar i x) b) :
    (i:ℝ)+j≤3*baseCopia x ∧ baseCopia (iterar j (iterar i x))≤razonCopia*baseCopia x := by
  have hy := CambiosFantasma.positivo hx i
  obtain ⟨hl,ht⟩ := banda_copia
  have hp : 0≤alfaCopia := by linarith
  have hs := copia_no_neg x
  have hu := crece_copia hx ha hi
  have hv := crece_copia hy hb hj
  constructor
  · unfold baseCopia
    linarith only [plazo_copia hx ha hi,plazo_copia hy hb hj,hu,mul_le_mul_of_nonneg_right ht hs,hs]
  unfold baseCopia
  rw [mul_add]
  have hm := razon_minima
  by_cases h1 : a=1
  · by_cases h2 : b=1
    · subst a b
      have he := crece_copia hx ha (juntar_uno hi hj)
      rw [sumar] at he
      have hw : alfaCopia≤razonCopia := by unfold razonCopia; nlinarith
      linarith only [he,mul_le_mul_of_nonneg_right hw hs,hm]
    have hf := avance_no_uno hy hb h2 hj
    have hw := mul_le_mul_of_nonneg_left hu (show 0≤2*alfaCopia/3 by positivity)
    unfold razonCopia at hm ⊢
    linarith only [hf,hw,hm]
  have hf := avance_no_uno hx ha h1 hi
  have hw := mul_le_mul_of_nonneg_left hf hp
  unfold razonCopia at hm ⊢
  linarith only [hv,hw,hm,ht]

#print axioms razon_minima
#print axioms juntar_uno
#print axioms pareja_copia
end Camaleonas
