/- El giro de un tercio compara tres parejas de bloques. Elegimos la que
   tiene menos diferencias después de fijar una fase mínima. -/
import PlazoGiros
namespace Camaleonas
open Salidas TresUnos

structure Tercios (l x y z : ℕ) : Prop where
  largo : 0<l
  xy : iterar l x=y
  yz : iterar l y=z
  zx : iterar l z=x
  distinta : x≠y

variable {l x y z : ℕ}

theorem Tercios.rot (h : Tercios l x y z) : Rotacion (3*l) x y := by
  refine ⟨by have := h.largo; omega,?_,⟨l,h.xy⟩,h.distinta⟩
  rw [show 3*l=l+(l+l) by omega,sumar,h.xy,sumar,h.yz,h.zx]

theorem Tercios.sigue (h : Tercios l x y z) : Tercios l y z x := by
  refine ⟨h.largo,h.yz,h.zx,h.xy,?_⟩
  intro he
  have ht := congrArg (iterar l) he
  rw [h.yz,h.zx] at ht
  exact h.distinta (he.trans ht).symm

theorem Tercios.total (h : Tercios l x y z) :
    desacuerdos (3*l) x y=desacuerdos l x y+desacuerdos l y z+desacuerdos l z x := by
  rw [show 3*l=l+(l+l) by omega,desacuerdos_suma,h.xy,h.yz,
    desacuerdos_suma,h.yz,h.zx,add_assoc]

theorem Tercios.girar (h : Tercios l x y z) (i : ℕ) (hi : i≤3*l) :
    Tercios l (iterar i x) (iterar i y) (iterar i z) ∧
    desacuerdos (3*l) (iterar i x) (iterar i y)=desacuerdos (3*l) x y := by
  obtain ⟨hr,he⟩ := girar_par h.rot i hi
  exact ⟨⟨h.largo,by rw [←sumar,add_comm,sumar,h.xy],by rw [←sumar,add_comm,sumar,h.yz],
    by rw [←sumar,add_comm,sumar,h.zx],hr.distinta⟩,he⟩

theorem Tercios.elegir (h : Tercios l x y z) (hs : desacuerdos (3*l) x y≤236) :
    ∃ u v, Rotacion (3*l) u v ∧ desacuerdos l u v≤78 ∧
    (u=x ∧ v=y ∨ u=y ∧ v=z ∨ u=z ∧ v=x) := by
  rw [h.total] at hs
  by_cases ha : desacuerdos l x y≤78
  · exact ⟨x,y,h.rot,ha,by simp⟩
  by_cases hb : desacuerdos l y z≤78
  · exact ⟨y,z,h.sigue.rot,hb,by simp⟩
  exact ⟨z,x,h.sigue.sigue.rot,by omega,by simp⟩

theorem Tercios.plazo (h : Tercios l x y z) (hs : desacuerdos (3*l) x y≤236)
    {b : ℕ} (hx : x<2^b) (hy : y<2^b) (hz : z<2^b) : l<plazoD b 78 := by
  obtain ⟨u,v,hr,hd,he⟩ := h.elegir hs
  exact plazo_desacuerdos (x:=u) (y:=v) (by omega) (by omega) hd
    (girar_par hr l (by omega)).1.distinta

set_option maxRecDepth 4096 in
theorem largo_tercios (h : Tercios l x y z) (hx : 0<x) (hm : ∀ i, x≤ iterar i x)
    (hs : desacuerdos (3*l) x y≤236) (hc : l<2^64 ∨ CotaRhin) : l<2^64 := by
  rcases hc with hl|hR
  · exact hl
  have hn := h.largo
  have hp := minimo_por_rhin hR (by omega : 2≤3*l) hx h.rot.vuelta hm
  have h0 : 3*l<2^(l.log2+1+2) := by rw [pow_add]; have := Nat.lt_log2_self (n:=l); omega
  have h1 := Nat.pow_lt_pow_left h0 (by decide : 15≠0)
  rw [←Nat.pow_mul,Nat.mul_comm (l.log2+1+2),Nat.mul_add 15 (l.log2+1)] at h1
  have hm' := Nat.lt_of_le_of_lt hp h1
  let b := 15*(l.log2+1)+15*2
  have hxy := cociente_rotacion h.rot
  have hxz := cociente_rotacion (show Rotacion (3*l) x z from
    ⟨h.rot.longitud,h.rot.vuelta,⟨l+l,by rw [sumar,h.xy,h.yz]⟩,h.sigue.sigue.distinta.symm⟩)
  have hv : desacuerdos (3*l) x z=desacuerdos (3*l) x y := by
    rw [h.total,show desacuerdos (3*l) x z=desacuerdos (3*l) z x by unfold desacuerdos; omega,
      h.sigue.sigue.total]
    omega
  rw [hv] at hxz
  have ht : 3^(desacuerdos (3*l) x y/2)≤2^188 :=
    (Nat.pow_le_pow_right (by decide) (show desacuerdos (3*l) x y/2≤118 by omega)).trans (by decide +kernel)
  have hh := Nat.mul_le_mul ht (show x+1≤2^b from hm')
  rw [mul_comm (2^188),←pow_add] at hh
  have hw := h.plazo hs (Nat.lt_of_lt_of_le hm' (Nat.pow_le_pow_right (by decide)
    (show b≤b+188 by omega))) (Nat.le_trans hxy hh) (Nat.le_trans hxz hh)
  unfold b at hw
  rw [Nat.add_assoc] at hw
  apply Nat.lt_of_not_ge
  intro he
  have hl := (Nat.le_log2 hn.ne').mpr he
  exact Nat.not_lt_of_le (Nat.log2_self_le hn.ne') (hw.trans (plazo_escalas (by decide +kernel) hl))

#print axioms Tercios.total
#print axioms Tercios.elegir
#print axioms largo_tercios
end Camaleonas
