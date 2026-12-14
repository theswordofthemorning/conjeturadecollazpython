/- El tamaño del grupo se elige una vez y se conserva al recorrer
   cualquier número de tramos. -/
import GruposMoviles
import CuentaCamaleonas
namespace Camaleonas.Movil
open Salidas CambiosFantasma CadenaDeCortes PuenteFases
variable {x b R K k : ℕ} {cs : List Tramo}

def margenCopia (R K : ℕ) := K.log2+1+8*R

theorem cerrado {g : ℕ} (hg : g∈fases) (l : ℕ) : referencia l g∈fases := by
  have ht : ∀ y ∈ fases, F y∈fases := by decide +kernel
  induction l generalizing g with
  | zero => exact hg
  | succ l ih => exact ih (ht g hg)

theorem precio_fases (hv : Valida cs) (hb : x<2^b) :
    cambios (-(x:ℤ)) cs ≤ 2^(b+8*cs.length) := by
  have ht : ∀ y ∈ fases, y≤136 := by decide +kernel
  have aux (ys : List Tramo) (hy : Valida ys) (g : ℕ) (hg : g∈fases) :
      cambios g ys ≤ (2^8)^ys.length := by
    induction ys generalizing g with
    | nil => simp [cambios]
    | cons c ys ih =>
      have hu := (hy c (by simp)).2
      rw [cambios,List.length_cons,pow_succ']
      exact Nat.mul_le_mul (by have := ht c.g hu; have := ht g hg; omega)
        (ih (fun u h => hy u (by simp [h])) _ (cerrado hu _))
  cases cs with
  | nil => simp [cambios]; exact Nat.succ_le_of_lt (by positivity)
  | cons c cs =>
    have hu := (hv c (by simp)).2
    rw [cambios,List.length_cons,pow_add,pow_mul,pow_succ',←mul_assoc]
    refine Nat.mul_le_mul ?_ (aux cs (fun u h => hv u (by simp [h])) _ (cerrado hu _))
    have := ht c.g hu
    omega

theorem cortar_copias {ys zs : List Tramo} (hi : Imitacion x (ys++zs)) :
    Imitacion x ys ∧ Imitacion (iterar (pasos ys) x) zs ∧
    pasos (ys++zs)=pasos ys+pasos zs := by
  induction ys generalizing x with
  | nil => simpa [pasos,iterar,Imitacion] using hi
  | cons c ys ih =>
    rw [List.cons_append,Imitacion] at hi
    obtain ⟨hy,hz,hl⟩ := ih hi.2
    rw [Imitacion,List.cons_append,pasos,pasos,sumar,hl,add_assoc]
    exact ⟨⟨hi.1,hy⟩,hz,rfl⟩

theorem copias (he : Estimacion R (8*R) K) (hr : 0<R)
    (hx : 0<x) (hb : x<2^b) (hv : Valida cs) (hi : Imitacion x cs) (hl : cs.length≤R*k) :
    pasos cs+(b+margenCopia R K)≤3^k*(b+margenCopia R K) := by
  induction k generalizing cs x b with
  | zero =>
    simp only [Nat.mul_zero,nonpos_iff_eq_zero,List.length_eq_zero_iff] at hl
    simp [hl,pasos]
  | succ k ih =>
    obtain ⟨hy,hz,ht⟩ := cortar_copias (ys:=cs.take R) (zs:=cs.drop R)
      (x:=x) (by rwa [List.take_append_drop])
    rw [List.take_append_drop] at ht
    have hm : Valida (cs.take R) := fun c h => hv c (List.take_subset _ _ h)
    have hn : Valida (cs.drop R) := fun c h => hv c (List.drop_subset _ _ h)
    have hw := coste he (by omega) hx hy (by rw [List.length_take]; omega)
    have hp := de_precio hr (hw.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (precio_fases hm hb) _)))
    have hq : pasos (cs.take R)+(b+margenCopia R K) ≤ 3*(b+margenCopia R K) := by
      rw [List.length_take] at hp
      unfold margenCopia
      omega
    rw [Nat.mul_succ] at hl
    have hu := ih (positivo hx _) (bits_salida hb _) hn hz (by rw [List.length_drop]; omega)
    rw [show b+pasos (cs.take R)+margenCopia R K=pasos (cs.take R)+(b+margenCopia R K)
      by omega] at hu
    rw [pow_succ,mul_assoc]
    exact le_trans (by omega) (hu.trans (Nat.mul_le_mul_left _ hq))

#check copias
#print axioms precio_fases
#print axioms copias
end Camaleonas.Movil
