/- La pareja elegida marca las posiciones de los tres bloques,
   incluso cuando la entrada pequeña pertenece al bloque restante. -/
import BandasTercios
import Pliegue
namespace Camaleonas
open Salidas TresUnos Real Finset

def pliegueTercio (l : ℕ) : ℕ :=
  if l<68915190853568049 then 0 else if l<630118245525664765 then 69 else 74

def bajoTrio (l x y z i : ℕ) :=
  i<l ∧ (iterar i x<2^130 ∨ iterar i y<2^130 ∨ iterar i z<2^130)

variable {l x y z : ℕ}

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 300 in
theorem TresCorta.agrupar (h : TresCorta l x y z) (hx : x<2^130) :
    ∃ u v, Pliegue l u v 258 78 (pliegueTercio l) (bajoTrio l x y z) := by
  obtain ⟨u,v,hr,hd,he⟩ := h.elegir h.pocos
  refine ⟨u,v,⟨h.largo,Or.inl hx⟩,fun hi => hi.1,hd,?_,?_⟩
  · intro hp
    have ha : plazoD 258 69+plazoD 258 39<68915190853568049 ∧
        plazoD 258 69+2*plazoD 258 8<68915190853568049 := by decide +kernel
    have hb : plazoD 258 74+plazoD 258 39<630118245525664765 ∧
        plazoD 258 74+2*plazoD 258 3<630118245525664765 := by decide +kernel
    unfold pliegueTercio at hp ⊢
    split
    · split at hp <;> omega
    split
    · exact ⟨by decide,by decide,ha.1.trans_le (by omega),ha.2.trans_le (by omega)⟩
    exact ⟨by decide,by decide,hb.1.trans_le (by omega),hb.2.trans_le (by omega)⟩
  · intro i j s hi hij hj hs
    have hw := (h.girar i (by omega)).caben hi.2
    have hb : iterar i u<2^258 ∧ iterar i v<2^258 := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have ht := desacuerdos_suma i (j-i) u v
    rw [Nat.add_sub_of_le hij] at ht
    exact plazo_desacuerdos hb.1 hb.2 (by omega)
      (by rw [←sumar,←sumar,Nat.add_sub_of_le hij]; exact (girar_par hr j (by omega)).1.distinta)

theorem TresCorta.cargos (h : TresCorta l x y z) (hx : x<2^130) :
    ∑ i ∈ range (3*l), cargo (iterar i x) ≤ 3*(79-pliegueTercio l)*(86*19) := by
  obtain ⟨u,v,hp⟩ := h.agrupar hx
  let marca := fun i => marcaDe (pliegueTercio l) 78 (desacuerdos i u v)
  have lado (w : ℕ) (hw : ∀ i, 2^71≤ iterar i w)
      (hs : ∀ {i}, Bajo l w i → bajoTrio l x y z i) :
      ∑ i ∈ range l, cargo (iterar i w) ≤ (79-pliegueTercio l)*(86*19) :=
    suma_por_marcas 86 marca hw
      (fun hi hj hij he => hp.igual (hs hi) (hs hj) hij he)
      (fun hi => hp.etiqueta (hs hi))
  have ha := lado x h.piso (fun hi => ⟨hi.1,Or.inl hi.2⟩)
  have hb := lado y h.sigue.piso (fun hi => ⟨hi.1,Or.inr (Or.inl hi.2)⟩)
  have hc := lado z h.sigue.sigue.piso (fun hi => ⟨hi.1,Or.inr (Or.inr hi.2)⟩)
  rw [show 3*l=l+(l+l) by omega,sum_range_add]
  simp only [sumar l,h.xy]
  rw [sum_range_add]
  simp only [sumar l,h.yz]
  omega

theorem TresCorta.ponderar (h : TresCorta l x y z) (hx : x<2^130) (ho : x%2=1) :
    27*2^71*brechaCiclo (3*l) (peso (3*l) x) ≤
      3*((79-pliegueTercio l:ℕ):ℝ)*(86*19)+(3*l:ℝ)*(9/2^59) := by
  have h0 : 2^71≤x := h.piso 0
  rw [(vuelta_log (by omega) h.rot.longitud h.rot.vuelta ho).1,mul_sum]
  have hp := sum_le_sum (s:=range (3*l)) (fun i _ => cota_ponderada (h.piso i))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hp
  apply le_trans hp
  exact add_le_add_left (by exact_mod_cast h.cargos hx) _

theorem rangos_tercios {q : ℕ} (hp : 0<brechaCiclo (3*l) q) (hl : l<topeTercios) :
    3*((79-pliegueTercio l:ℕ):ℝ)*(86*19)+(3*l:ℝ)*(9/2^59) < 27*2^71*brechaCiclo (3*l) q := by
  obtain ⟨_,ha,hb,hc⟩ := bandas_tercios l q hp
  have ht : (l:ℝ)<2451557791249091011 := by exact_mod_cast hl
  unfold pliegueTercio
  split
  · rename_i hv
    norm_num
    linarith [hc hv]
  split
  · rename_i hv
    norm_num
    linarith [hb hv]
  norm_num
  linarith [ha hl]

#print axioms Pliegue.igual
#print axioms TresCorta.agrupar
#print axioms TresCorta.cargos
#print axioms TresCorta.ponderar
#print axioms rangos_tercios
end Camaleonas
