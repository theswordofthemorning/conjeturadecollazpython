/- La misma discrepancia se cuenta en ambas mitades. Para estimar
   el cociente se restan las identidades logarítmicas de ida y vuelta. -/
import PlazoGiros
namespace Camaleonas
open Salidas TresUnos Real Finset

structure Opuestas (l x y : ℕ) : Prop where
  rot : Rotacion (2*l) x y
  ida : iterar l x=y

variable {l x y : ℕ}

theorem Opuestas.regreso (h : Opuestas l x y) : iterar l y=x := by
  rw [←h.ida,←sumar,←two_mul,h.rot.vuelta]

theorem Opuestas.doble (h : Opuestas l x y) :
    desacuerdos (2*l) x y=2*desacuerdos l x y := by
  rw [two_mul,desacuerdos_suma,h.ida,h.regreso]
  unfold desacuerdos
  omega

theorem Opuestas.girar (h : Opuestas l x y) (i : ℕ) (hi : i≤2*l) :
    Opuestas l (iterar i x) (iterar i y) ∧
    desacuerdos l (iterar i x) (iterar i y)=desacuerdos l x y := by
  obtain ⟨hr,he⟩ := girar_par h.rot i hi
  have hg : Opuestas l (iterar i x) (iterar i y) :=
    ⟨hr,by rw [←sumar,add_comm,sumar,h.ida]⟩
  rw [hg.doble,h.doble] at he
  exact ⟨hg,by omega⟩

theorem Opuestas.paridad (h : Opuestas l x y) :
    peso (2*l) x%2=desacuerdos l x y%2 := by
  rw [two_mul,PasoGiro.producto_pesos,h.ida]
  unfold desacuerdos
  have := ventaja_peso l x y
  omega

theorem plazo_mitad_larga (hR : CotaRhin) (h : Opuestas l x y) (hx : 0<x)
    (hm : ∀ i, x≤ iterar i x) {L r t : ℕ} (hl : 2^L≤l) (ht : 3^t≤2^r)
    (hf : plazoD (15*(L+1)+(15+r)) t < 2^L) : t<desacuerdos l x y := by
  have hn : 0<l := lt_of_lt_of_le (by positivity) hl
  have hp := minimo_por_rhin hR (by omega : 2≤2*l) hx h.rot.vuelta hm
  have hh := Nat.pow_lt_pow_left
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=l)) (by decide : 0<2)) (by decide : 15≠0)
  rw [Nat.mul_pow 2 (2^(l.log2+1)),←Nat.pow_mul,Nat.mul_comm (l.log2+1),
    Nat.mul_comm (2^15),←Nat.pow_add] at hh
  apply Nat.lt_of_not_ge
  intro hd
  have he : desacuerdos (2*l) x y/2=desacuerdos l x y := by rw [h.doble]; omega
  have hz : 3^(desacuerdos (2*l) x y/2)≤2^r := by
    rw [he]
    exact (Nat.pow_le_pow_right (by decide) hd).trans ht
  have hw := plazo_media_vuelta h.rot h.ida (Nat.lt_of_le_of_lt hp hh) hz
  rw [he,Nat.add_assoc] at hw
  have hu := Nat.lt_of_lt_of_le hw (plazo_mono (Nat.le_refl _) hd)
  have hs := (Nat.le_log2 hn.ne').mpr hl
  exact Nat.not_lt_of_le (Nat.log2_self_le hn.ne') (Nat.lt_trans hu (plazo_escalas hf hs))

set_option maxRecDepth 4096 in
theorem mitad_acotada (h : Opuestas l x y) (hx : 0<x) (hm : ∀ i, x≤ iterar i x)
    (hd : desacuerdos l x y≤81) (hc : l<2^66 ∨ CotaRhin) : l<2^66 := by
  rcases hc with hl|hR
  · exact hl
  exact Nat.lt_of_not_ge fun hl => Nat.not_lt_of_le hd
    (plazo_mitad_larga (r:=129) hR h hx hm hl (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 4096 in
theorem mitad_extensa (hR : CotaRhin) (h : Opuestas l x y) (hx : 0<x)
    (hl : 2^100≤l) : 133≤desacuerdos l x y := by
  obtain ⟨i,hi,hm⟩ := indice_minimo h.rot.longitud h.rot.vuelta
  obtain ⟨hg,he⟩ := h.girar i hi.le
  rw [←he]
  exact plazo_mitad_larga (t:=132) (r:=210) hR hg (PasoGiro.iterado_positivo hx i) hm hl
    (by decide +kernel) (by decide +kernel)

theorem razon_mitad {u v : ℕ} (hu : iterar l u=v) (hv : iterar l v=u)
    (hm : ∀ i, 2^71≤ iterar i u) (hl : l<2^66) (hd : desacuerdos l u v≤81) :
    v<2^65*u := by
  have h0 : 0<u := lt_of_lt_of_le (by decide : 0<2^71) (hm 0)
  have h1 : 0<v := hu ▸ PasoGiro.iterado_positivo h0 l
  have hx := log_recorrido h0 l
  have hy := log_recorrido h1 l
  rw [hu] at hx
  rw [hv] at hy
  have hb : ∑ i ∈ range l, errorImpar (iterar i u) ≤ 1 := by
    apply le_trans (b:=∑ _i ∈ range l, (1:ℝ)/(3*2^71))
    · apply sum_le_sum
      intro i _
      have hi : (2:ℝ)^71≤ iterar i u := by exact_mod_cast hm i
      exact (signo_error (PasoGiro.iterado_positivo h0 i)).2.trans
        (one_div_le_one_div_of_le (by positivity) (by linarith))
    · rw [sum_const,card_range,nsmul_eq_mul]
      have ht : (l:ℝ)<2^66 := by exact_mod_cast hl
      linarith
  have hc : 0≤ ∑ i ∈ range l, errorImpar (iterar i v) :=
    sum_nonneg fun i _ => (signo_error (PasoGiro.iterado_positivo h1 i)).1
  have hp : peso l u ≤ peso l v + 81 := by
    unfold desacuerdos at hd
    have := ventaja_peso l u v
    omega
  have hw : (peso l u:ℝ) ≤ peso l v + 81 := by exact_mod_cast hp
  have hz := mul_le_mul_of_nonneg_right hw (Real.log_pos (by norm_num : (1:ℝ)<3)).le
  have hs : (v:ℝ)<2^65*u := by
    rw [←Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
    push_cast
    unfold brechaCiclo at hx hy
    obtain ⟨h2,_,_,h3⟩ := bandas_log
    linarith
  exact_mod_cast hs

theorem razones_opuestas (h : Opuestas l x y) (hm : ∀ i, 2^71≤ iterar i x)
    (hl : l<2^66) (hd : desacuerdos l x y≤81) (i : ℕ) (hi : i≤l) :
    iterar i y<2^65*iterar i x ∧ iterar i x<2^65*iterar i y := by
  obtain ⟨hg,he⟩ := h.girar i (by omega)
  constructor
  · exact razon_mitad hg.ida hg.regreso (fun j => by rw [←sumar]; exact hm _) hl (he.le.trans hd)
  · apply razon_mitad hg.regreso hg.ida _ hl
    · unfold desacuerdos at he hd ⊢
      omega
    · intro j
      rw [←h.ida,←sumar,←sumar]
      exact hm _

#print axioms Opuestas.doble
#print axioms Opuestas.paridad
#print axioms mitad_acotada
#print axioms mitad_extensa
#print axioms razones_opuestas
end Camaleonas
