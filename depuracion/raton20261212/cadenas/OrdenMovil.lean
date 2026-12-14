/- Si ningún múltiplo pequeño del desplazamiento vuelve exactamente,
   queda una alternativa entre dos plazos para el período. -/
import CercaniaMovil
namespace Camaleonas.Movil
open Salidas CadenaDeCortes
variable {n x h d b s a R K : ℕ}

theorem minimo (hR : CotaRhin) (hc : CicloPropio n x)
    (hd : 0<d) (hu : d<n) (hb : n.log2+1≤b) (hs : distancia d n x≤s) :
    ∃ m, m<2^(15*b) ∧ iterar n m ≠ iterar n (iterar d m) ∧ distancia d n m≤s := by
  have hr := hc.rotacion hd hu
  obtain ⟨i,_,hm⟩ := indice_minimo hr.longitud hr.vuelta
  obtain ⟨hg,he⟩ := girar_sin_tope hr i
  have hy : iterar i (iterar d x)=iterar d (iterar i x) := by rw [←sumar,add_comm,sumar]
  rw [hy] at hg he
  have hl := minimo_por_rhin hR hc.largo (PasoGiro.iterado_positivo hc.positivo i) hg.vuelta hm
  have hn := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hb)
  have ht := Nat.pow_lt_pow_left hn (by decide : 15≠0)
  rw [←pow_mul,mul_comm b] at ht
  exact ⟨iterar i x,hl.trans_lt ht,by rw [hg.vuelta,vuelta_rotada hg]; exact hg.distinta,
    he.le.trans hs⟩

theorem disyuncion (he : Estimacion R (8*R) K) (hr : 0<R)
    (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (hu : h<n) (hs : distancia h n x≤s) (hp : 82≤s) (ha : 2≤a)
    (ho : ∀ t, 0<t → t<a → ¬ n ∣ t*h) :
    n≤s*radio n a s+a*s^2 ∨ n≤3^(a*s/R+1)*(15*s+margen (s^2) R K) := by
  by_cases hl : n≤s*radio n a s+a*s^2
  · exact Or.inl hl
  right
  obtain ⟨d,hd,hd',hdn,hw⟩ := vecino hR hc hh hu hs hp ha (by omega) ho
  have hb := log_por_distancia hR hc hh hu hs hp
  obtain ⟨m,hm,hn,ht⟩ := minimo hR hc hd hdn hb hw
  have hi := longitud he hr hd hm hn ht
  apply le_trans (le_trans (Nat.le_add_right _ _) hi)
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  unfold margen ancho
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd'.le)) _)) _

#print axioms disyuncion
end Camaleonas.Movil
