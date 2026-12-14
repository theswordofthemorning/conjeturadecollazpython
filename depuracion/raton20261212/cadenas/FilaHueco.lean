/- Cota local de la forma real después de extraer los factores de
   los dos lugares finitos. El número p sólo cuenta impares del hueco. -/
import DesfaseAfin
namespace Camaleonas.Huecos
open Salidas TresUnos PasoGiro
variable {D U V K : ℤ} {d x h : ℕ}

def diferencia (d x : ℕ) (D U V : ℤ) :=
  2^d*(D*(iterar d x:ℤ)+V)-3^peso d x*(D*(x:ℤ)+U)

theorem precio_hueco (hD : |D|≤K) (hU : |U|≤K) (hV : |V|≤K) :
    |diferencia d x D U V|≤3*K*2^(d-peso d x)*3^peso d x := by
  let p := peso d x
  let F := (2:ℤ)^(d-p)*3^p
  have hK : 0≤K := (abs_nonneg _).trans hD
  have hv : (2:ℤ)^d≤F := by
    have ht : (2:ℤ)^p≤3^p := by gcongr; norm_num
    have hl : p≤d := longitud_peso d x
    have he := mul_le_mul_of_nonneg_left ht (show (0:ℤ)≤2^(d-p) by positivity)
    rwa [←pow_add,Nat.sub_add_cancel hl] at he
  have hu : (3:ℤ)^p≤F := le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by norm_num))
  have hc : |D*coste d x|≤K*F := by
    rw [abs_mul]
    exact mul_le_mul hD (coste_acotado d x) (abs_nonneg _) hK
  have h1 : |(2:ℤ)^d*V|≤K*F := by
    rw [mul_comm,abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤2^d)]
    exact mul_le_mul hV hv (by positivity) hK
  have h2 : |(3:ℤ)^p*U|≤K*F := by
    rw [mul_comm,abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤3^p)]
    exact mul_le_mul hU hu (by positivity) hK
  have he : diferencia d x D U V=D*coste d x+2^d*V-3^p*U := by
    unfold diferencia coste p; ring
  rw [he]
  calc
    _ ≤ |D*coste d x|+|2^d*V|+|3^p*U| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ K*F+K*F+K*F := by gcongr
    _ = _ := by unfold F p; ring

theorem identificacion (R : ℤ) (hl : Limpio x h d) (hD : D=R*factor h x) :
    R*resto h (iterar d x) = D*iterar d x+R*coste h (iterar d x) := by
  rw [descomponer,hD,factor,factor,igual_peso hl]; ring

theorem fusion {a b e f i j H M : ℕ} (hi : i≤H)
    (he : a≤e) (hf : b≤f) (hs : f+j<e+i+M) :
    b≤max a (min e b)+(H+M) := by omega

#print axioms precio_hueco
#print axioms identificacion
#print axioms fusion
end Camaleonas.Huecos
