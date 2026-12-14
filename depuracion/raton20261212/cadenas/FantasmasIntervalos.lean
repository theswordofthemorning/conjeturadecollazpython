/- Todo error frente a un patrón con multiplicador al menos uno se
   cubre con r intervalos sólo pagando una fracción del horizonte. -/
import EnsancheIntervalos
namespace Camaleonas.Intervalos
open Salidas Subespacios TresUnos PasoGiro Finset
variable {x n k h : ℕ} {w : ℕ → ℕ}

theorem tras_retorno (hx : 0<x) (hh : 0<h) (hw : ∀ t, w (t+h)=w t)
    (hp : 2^h≤3^(∑ i ∈ range h, w i))
    (he : iterar k x=iterar k (iterar h x)) :
    ∀ t, k≤t → ∃ i<h, Error x w (t+i) := by
  intro t ht
  have hv : iterar t x=iterar t (iterar h x) := by
    rw [←Nat.add_sub_of_le ht,sumar,sumar,he]
  by_contra! hu
  have hf : ∀ i<h, iterar (t+i) x%2=w (t+i) := fun i hi => not_ne_iff.mp (hu i hi)
  have ha : iterar h (iterar t x)=iterar t x := by
    rw [←sumar,add_comm,sumar]
    exact hv.symm
  exact sin_cola hx hh hw hp ha (cola_exacta hw hh hv hf)

theorem fantasmas (hs : ConcentracionPesos) (r : ℕ) :
    ∃ A : ℕ, ∀ {n x h b : ℕ} {w : ℕ → ℕ} {J : Finset (ℕ × ℕ)},
      0<x → x<2^b → 0<h → (∀ t, w (t+h)=w t) →
      2^h≤3^(∑ i ∈ range h, w i) → J.card≤r → Variables (Error x w) n J →
      n≤33*coste J+A*(b+h) := by
  obtain ⟨K,hK⟩ := hs r
  refine ⟨33*r+17+K,?_⟩
  intro n x h b w J hx hb hh hw hp hr hc
  have hb' : 0<b := by by_contra! he; simp [show b=0 by omega] at hb; omega
  let k := 32*(coste J+r*h)+16*(b+h)+K*(h+1)
  have hu := Nat.mul_le_mul_right h hr
  have ht : n≤k+coste J+r*h+h := by
    by_cases hl : k+h≤n
    · have he : iterar k x=iterar k (iterar h x) := by
        by_contra hd
        have ha := ensanche hw hc hl
        have hj : (J.image (ensanchar h)).card≤r := card_image_le.trans hr
        have hi := precio_ensanche J h
        have hq : 32*coste (J.image (ensanchar h))≤k := by unfold k; omega
        have hz := hb.trans_le (Nat.pow_le_pow_right (by decide) (show b≤b+h by omega))
        have := hK hx (iterado_positivo hx h) hz (salida_bits hb h) hd
          (by unfold k; omega) hj hq ha (desfase x k h)
        unfold k at this
        omega
      have := sin_ventana hc (fun t h1 _ => tras_retorno hx hh hw hp he t h1)
      omega
    omega
  have := Nat.mul_le_mul_left K (show h+1≤b+h by omega)
  have := Nat.mul_le_mul_left r (show h≤b+h by omega)
  rw [add_mul,add_mul,mul_assoc 33]
  unfold k at ht
  omega

#check fantasmas
#print axioms tras_retorno
#print axioms fantasmas
end Camaleonas.Intervalos
