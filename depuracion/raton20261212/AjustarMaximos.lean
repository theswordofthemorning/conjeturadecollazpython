/- La cantidad 5q−2u es 752 en las tres filas. Una división común ajusta la escala. -/
import MaximosPeso

namespace Camaleonas
open Salidas TresUnos

def escalaMaximo (n s : Nat) := (5*s-2*n-17)/752

theorem escala_grande {u q d w c b e f n s K : Nat} (he : Escalon u q d w c b e f)
    (hn : 1000*(K+1)≤n) (hs : c*n<b*s) : K≤escalaMaximo n s := by
  unfold escalaMaximo
  cases he <;> omega

theorem ajuste_maximo {u q d w c b e f n s B : Nat} (he : Escalon u q d w c b e f)
    (hs : c*n<b*s) (hp : s≤n) (hu : f*s≤e*n+B) (hk : 32768≤escalaMaximo n s) :
    let k := escalaMaximo n s
    let a := u*k-n
    let v := q*k-s
    a+n=u*k ∧ v+s=q*k ∧ k≤50*a ∧ a≤(d+1)*k+B ∧ 5*v+17≤2*a ∧ 2*a≤5*v+768 := by
  dsimp only [escalaMaximo] at *
  cases he <;> omega

theorem coste_escala {u q d w c b e f a v k x y B : Nat} (he : Escalon u q d w c b e f)
    (ha : a≤(d+1)*k+B) (hv : 2*a≤5*v+768) (hk : 10*(B+x.log2+400)≤k)
    (hc : 3^v*y≤2^a*x) : 3^(w*k)*y ≤ 2^(d*k+4*k/5) := by
  have hl := Nat.le_trans hc (Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_log2_self (n:=x))))
  rw [←Nat.pow_add] at hl
  rcases Nat.le_total v (w*k) with h|h
  · have ht : 3^(w*k-v)≤2^(2*(w*k-v)) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have hb := Nat.mul_le_mul ht hl
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel h,←Nat.pow_add] at hb
    apply Nat.le_trans hb
    apply Nat.pow_le_pow_right (by decide)
    cases he <;> omega
  · apply Nat.le_of_mul_le_mul_left (c:=2^(v-w*k)) _ (Nat.pow_pos (by decide))
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) (v-w*k)))
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel h,←Nat.pow_add]
    apply Nat.le_trans hl
    apply Nat.pow_le_pow_right (by decide)
    cases he <;> omega

theorem datos_escalon {u q d w c b e f : Nat} (he : Escalon u q d w c b e f) :
    FilaDePeso u q ∧ TresNiveles.Margen u q d w ∧ 5*q-2*u=752 := by
  cases he
  · exact ⟨by unfold FilaDePeso; omega,TresNiveles.margenes.1,rfl⟩
  · exact ⟨by unfold FilaDePeso; omega,TresNiveles.margenes.2.1,rfl⟩
  · exact ⟨by unfold FilaDePeso; omega,TresNiveles.margenes.2.2,rfl⟩

#print axioms escala_grande
#print axioms ajuste_maximo
#print axioms coste_escala
end Camaleonas
