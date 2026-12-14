/- A lo largo de un tramo que sigue a su propio desplazamiento h
   se conserva el peso de la ventana de h entradas. -/
import HuecoAfin
namespace Camaleonas.Huecos
open Salidas TresUnos PasoGiro Intervalos Subespacios Finset
variable {x y h d : ℕ}

def Limpio (x h d : ℕ) := ∀ i<d, ¬Malo x h i

theorem sin_diferencias (hp : ∀ i<d, iterar i x%2=iterar i y%2) :
    desacuerdos d x y=0 := by
  rw [cantidad_desacuerdos]
  apply sum_eq_zero
  intro i hi
  rw [if_pos (hp i (mem_range.mp hi))]

theorem igual_peso (hl : Limpio x h d) : peso h (iterar d x)=peso h x := by
  have he := sin_diferencias (x:=x) (y:=iterar h x) (d:=d)
    (fun i hi => not_ne_iff.mp (fun e => hl i hi (.inl e)))
  have hs := ventaja_peso d x (iterar h x)
  have hv := producto_pesos h d x
  rw [add_comm,producto_pesos] at hv
  unfold desacuerdos at he
  omega

def resto (h x : ℕ) : ℤ := (2:ℤ)^h*((iterar h x:ℤ)-x)

theorem descomponer (h x : ℕ) :
    resto h x=factor h x*x+coste h x := by unfold resto factor coste; ring

theorem transportar (hl : Limpio x h d) :
    (2:ℤ)^d*resto h (iterar d x)=3^peso d x*resto h x := by
  have he := sin_diferencias (x:=x) (y:=iterar h x) (d:=d)
    (fun i hi => not_ne_iff.mp (fun e => hl i hi (.inl e)))
  have hs := sin_discrepar he
  rw [resto,resto,←sumar,add_comm d h,sumar]
  rw [mul_left_comm,mul_left_comm ((3:ℤ)^_),←neg_sub (iterar d x:ℤ),
    ←neg_sub (x:ℤ),mul_neg,hs,mul_neg,mul_neg,mul_neg]

theorem divisible (he : desacuerdos d x y=0) : (2:ℤ)^d ∣ (x:ℤ)-y := by
  have hv := dvd_mul_right ((2:ℤ)^d) ((iterar d x:ℤ)-iterar d y)
  rw [sin_discrepar he,←Int.natAbs_dvd_natAbs,Int.natAbs_mul,
    Int.natAbs_pow,Int.natAbs_pow] at hv
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  exact (Nat.Coprime.pow d (peso d x) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left hv

theorem primera (hx : x≠iterar h x) :
    ∃ e : ℕ, Limpio x h e ∧ Distinta x (iterar h x) e ∧
      ∃ u : ℤ, Odd u ∧ resto h x=2^(h+e)*u := by
  classical
  have ha : ∃ j, Distinta x (iterar h x) j := by
    by_contra! hu
    let z := ((x:ℤ)-iterar h x).natAbs
    have hd := divisible (sin_diferencias (x:=x) (y:=iterar h x) (d:=z)
      (fun i _ => not_ne_iff.mp (hu i)))
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow] at hd
    have hp : 0<z := Int.natAbs_pos.mpr (by omega)
    exact Nat.lt_two_pow_self.not_ge (Nat.le_of_dvd hp hd)
  let e := Nat.find ha
  have he : Distinta x (iterar h x) e := Nat.find_spec ha
  have hw := sin_diferencias (x:=x) (y:=iterar h x) (d:=e)
    (fun i hi => not_ne_iff.mp (Nat.find_min ha hi))
  refine ⟨e,?_,he,?_⟩
  · intro i hi hm
    rcases hm with hv|hv
    · exact Nat.find_min ha hi hv
    · exact he (congrArg (·%2) (reunion hv e hi.le))
  · obtain ⟨u,hu⟩ := divisible hw
    have hv := sin_discrepar hw
    rw [hu,mul_left_comm ((3:ℤ)^_)] at hv
    have hc := mul_left_cancel₀ (by positivity : (2:ℤ)^e≠0) hv
    refine ⟨-u,?_,?_⟩
    · unfold Distinta at he
      by_contra! h
      rw [Int.odd_iff] at h
      have hs : Even u := by rw [Int.even_iff]; omega
      have hh := hs.mul_left ((3:ℤ)^peso e x)
      rw [←hc,Int.even_iff] at hh
      omega
    · rw [resto,←neg_sub (x:ℤ),hu,pow_add]; ring

#print axioms igual_peso
#print axioms transportar
#print axioms primera
end Camaleonas.Huecos
