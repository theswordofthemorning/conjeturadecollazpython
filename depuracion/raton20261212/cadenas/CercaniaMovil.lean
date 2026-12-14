/- Dos denominadores distintos. Si el período es grande, se puede
   usar el menor de ambos y el error más pequeño. -/
import RadioExacto
import GiroMultiple
namespace Camaleonas.Movil
open Salidas CadenaDeCortes
variable {n x h s a R K : ℕ}

theorem localizar (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (hu : h<n) (hs : distancia h n x≤s) (hp : 82≤s) (ha : 2≤a)
    (hn : s*radio n a s+a*s^2<n) :
    ∃ t k, 0<t ∧ t<a ∧ CercaMultiplo n h t k (s^2) := by
  have hl := log_por_distancia hR hc hh hu hs hp
  have hd : siguienteAncho (s/2)≤s := by unfold siguienteAncho; omega
  have hb : anchoGiro n (s+1) s ≤ s^2 := by
    unfold anchoGiro
    have he : (s+1+1)/2+15≤s := by omega
    have ht := Nat.mul_le_mul_right s he
    rw [add_mul] at ht
    have hw := Nat.mul_le_mul_left ((s+1+1)/2) hd
    rw [pow_two]
    omega
  obtain ⟨v,w,hv,hv',hw⟩ := retorno_corto hR hc.largo hc.positivo (hc.rotacion hh hu)
    rfl hs (by omega)
  have hw' : CercaMultiplo n h v w (s^2) := by
    unfold CercaMultiplo at *
    omega
  by_cases ht : v<a
  · exact ⟨v,w,hv,ht,hw'⟩
  obtain ⟨t,k,ht',hta,hk⟩ := aproximacion hR hc hh hu hs ha
  have he : v*radio n a s+t*s^2<n :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ hv') (Nat.mul_le_mul_right _ hta.le)) hn
  exact ⟨t,k,ht',hta,reducir_error hw' (determinante_nulo hk hw' he) ht' (by omega)⟩

theorem vecino (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (hu : h<n) (hs : distancia h n x≤s) (hp : 82≤s) (ha : 2≤a)
    (hn : s*radio n a s+a*s^2<n) (ho : ∀ t, 0<t → t<a → ¬ n ∣ t*h) :
    ∃ d, 0<d ∧ d<s^2 ∧ d<n ∧ distancia d n x≤a*s := by
  obtain ⟨t,k,ht,ht',hk⟩ := localizar hR hc hh hu hs hp ha hn
  obtain ⟨d,hd,hb,he⟩ := acortar hc (hc.rotacion hh hu) hk (ho t ht ht')
  have hz : s^2≤a*s^2 := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨d,hd,hb,by omega,he.trans (Nat.mul_le_mul ht'.le hs)⟩

#print axioms vecino
end Camaleonas.Movil
