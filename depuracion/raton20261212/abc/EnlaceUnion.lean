/- Cambio de período tras un hueco. El determinante usa sólo
   el último período de la izquierda, el hueco y el primero de la derecha. -/
import CocienteUnion
namespace Camaleonas.Uniones
open Salidas TresUnos PasoGiro
variable {x y h r g j s : ℕ} {k l : ℤ}

def enlace (h r g j x : ℕ) : ℤ :=
  let y := iterar (h+r) x
  let z := iterar g y
  pendiente h x*pendiente j z*aditivo g y +
  2^g*pendiente h x*aditivo j z -
  3^peso g y*pendiente j z*aditivo h (iterar r x)

theorem igualdad (ha : Extremos x h r k) (hb : Extremos (iterar g (iterar (h+r) x)) j s l) :
    (2:ℤ)^(g+(j+s))*(pendiente h x*l) -
      3^(peso (h+r) x+peso g (iterar (h+r) x))*
        (pendiente j (iterar g (iterar (h+r) x))*k)=enlace h r g j x := by
  rw [pow_add,pow_add]
  unfold enlace
  dsimp only
  rw [show aditivo g (iterar (h+r) x) = (2:ℤ)^g*iterar g (iterar (h+r) x)-3^peso g (iterar (h+r) x)*iterar (h+r) x from rfl]
  linear_combination
    (3:ℤ)^peso g (iterar (h+r) x)*pendiente j (iterar g (iterar (h+r) x))*ha.salida -
    2^g*pendiente h x*hb.entrada

theorem enlace_corto (h r g j x : ℕ) :
    (enlace h r g j x).natAbs ≤ 3*3^(h+j)*escala g (peso g (iterar (h+r) x)) := by
  let y := iterar (h+r) x
  let p := peso g y
  let z := iterar g y
  have hu : 2^g≤escala g p := by
    have hh := Nat.mul_le_mul_left (2^(g-p)) (Nat.pow_le_pow_left (by decide : 2≤3) p)
    rw [←pow_add,Nat.sub_add_cancel (show p≤g from longitud_peso _ _)] at hh
    exact hh
  have hv : 3^p≤escala g p := Nat.le_mul_of_pos_left _ (by positivity)
  unfold enlace
  refine (Int.natAbs_sub_le _ _).trans ?_
  refine (Nat.add_le_add_right (Int.natAbs_add_le _ _) _).trans ?_
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  have ha := Nat.mul_le_mul (Nat.mul_le_mul (pendiente_corta h x) (pendiente_corta j z))
    (error_afin g y)
  have hb := Nat.mul_le_mul (Nat.mul_le_mul hu (pendiente_corta h x)) (error_corto j z)
  have hc := Nat.mul_le_mul (Nat.mul_le_mul hv (pendiente_corta j z)) (error_corto h (iterar r x))
  refine (Nat.add_le_add (Nat.add_le_add ha hb) hc).trans ?_
  unfold p y
  rw [pow_add]; exact le_of_eq (by ring)

structure Datos (n m g p H x i u v c : ℕ) : Prop where
  positivos : 0<u ∧ 0<v
  peso : p≤g
  antes : i≤n+g
  suma : Suma (3^i*u) (2^(g+m)*v) c
  izquierda : 2^n*u≤3^H*(x+1)
  corto : c≤3*3^H*escala g p

theorem datos (ha : Tramo x h r) (hb : Tramo (iterar g (iterar (h+r) x)) j s) :
    ∃ i u v, Datos (h+r) (j+s) g (peso g (iterar (h+r) x)) (h+j) x i u v
      (enlace h r g j x).natAbs := by
  obtain ⟨k,hk⟩ := extremos ha
  obtain ⟨l,hl⟩ := extremos hb
  let y := iterar (h+r) x
  let z := iterar g y
  let i := peso (h+r) x+peso g y
  let u := pendiente j z*k
  let v := pendiente h x*l
  have he : (2:ℤ)^(g+(j+s))*v-3^i*u=enlace h r g j x := igualdad hk hl
  have hd := signos ((3:ℤ)^i*u) (2^(g+(j+s))*v)
  rw [←neg_sub,he,Int.natAbs_neg,Int.natAbs_mul _ u,Int.natAbs_mul _ v,
    Int.natAbs_pow,Int.natAbs_pow] at hd
  refine ⟨i,u.natAbs,v.natAbs,⟨Int.natAbs_pos.mpr
    (mul_ne_zero (pendiente_no_nula hb.positivo _) hk.no_nulo),
    Int.natAbs_pos.mpr (mul_ne_zero (pendiente_no_nula ha.positivo _) hl.no_nulo)⟩,
    longitud_peso _ _,Nat.add_le_add (longitud_peso _ _) (longitud_peso _ _),hd,?_,
    enlace_corto _ _ _ _ _⟩
  unfold u
  rw [Int.natAbs_mul,mul_left_comm,pow_add 3, mul_comm (3^h),mul_assoc]
  exact Nat.mul_le_mul (pendiente_corta j z) (tamano hk)

#print axioms igualdad
#print axioms enlace_corto
#print axioms datos
end Camaleonas.Uniones
