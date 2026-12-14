/- Recurrencia hasta entrar en la cola de peso obligatoriamente positivo.
   Aquí r denota las diferencias que aún se permiten. -/
import ColaPositiva
namespace Camaleonas
open Salidas TresUnos

def antesCola (P h r : ℕ) :=
  razonPeso h (min h (min (r+(h-48)) (631*h/1000+(2*P-r))))

def parAntesCola (P h r : ℕ) := min (antesCola P h r*antesCola P h (r-1))
  (maximoPeso h*razonPeso h (h-1))

def precioRetorno (P h : ℕ) : ℕ → ℕ
  | 0 => 1000
  | k+1 =>
    let r := 2*(k+1)
    let e := escalaPeso h
    1000 + (1000*antesCola P h r*e+parAntesCola P h r*precioRetorno P h k+(e*e-1))/(e*e)

variable {P h r x n k : ℕ}

theorem ColaPeso.antes (c : ColaPeso P h x n r) (hw : peso h x≤r+(h-48)) :
    factorVentana h (peso h x)*escalaPeso h ≤ (antesCola P h r:ℝ) :=
  factor_directo c.ancho (le_min (PasoGiro.longitud_peso _ _) (le_min hw c.primero))

theorem ColaPeso.par_antes {y m : ℕ} (c : ColaPeso P h x n r)
    (cu : ColaPeso P h y m (r-1)) (hw : peso h x≤r+(h-48)) (hv : peso h y≤r-1+(h-48))
    (hne : peso h x≠peso h y) :
    factorVentana h (peso h x)*escalaPeso h*(factorVentana h (peso h y)*escalaPeso h)
      ≤ (parAntesCola P h r:ℝ) := by
  have pos (p : ℕ) : 0≤factorVentana h p*escalaPeso h :=
    mul_nonneg (factor_no_neg h p) (Nat.cast_nonneg _)
  unfold parAntesCola
  rw [Nat.cast_min,Nat.cast_mul,Nat.cast_mul]
  apply le_min
  · exact mul_le_mul (c.antes hw) (cu.antes hv) (pos _) (Nat.cast_nonneg _)
  have hx := PasoGiro.longitud_peso h x
  have hy := PasoGiro.longitud_peso h y
  by_cases hh : peso h y<h
  · exact mul_le_mul (factor_max c.ancho hx _) (factor_directo c.ancho (by omega)) (pos _) (Nat.cast_nonneg _)
  rw [mul_comm]
  exact mul_le_mul (factor_max c.ancho hy _) (factor_directo c.ancho (by omega)) (pos _) (Nat.cast_nonneg _)

theorem redondear_retorno (hh : 0<h) (k : ℕ) :
    1000*(escalaPeso h*escalaPeso h)+1000*antesCola P h (2*(k+1))*escalaPeso h+
    parAntesCola P h (2*(k+1))*precioRetorno P h k ≤
    precioRetorno P h (k+1)*(escalaPeso h*escalaPeso h) := by
  have hd := escala_pos hh
  have aux (a b : ℕ) (hb : 0<b) : a≤(a+(b-1))/b*b := by
    have ht := Nat.mod_add_div (a+(b-1)) b
    have hu := Nat.mod_lt (a+(b-1)) hb
    rw [mul_comm b] at ht
    omega
  rw [precioRetorno,add_mul,add_assoc]
  exact Nat.add_le_add_left (aux _ _ (Nat.mul_pos hd hd)) _

theorem ColaPeso.coste_retorno (c : ColaPeso P h x n (2*(k+1)))
    (hw : peso h x≤2*(k+1)+(h-48)) {t : ℝ}
    (ht : factorVentana h (peso h x)*escalaPeso h*(t*escalaPeso h) ≤
      (parAntesCola P h (2*(k+1)):ℝ)) :
    1000+1000*factorVentana h (peso h x)+
      precioRetorno P h k*factorVentana h (peso h x)*t ≤ (precioRetorno P h (k+1):ℝ) := by
  have he : (0:ℝ)<escalaPeso h := by exact_mod_cast escala_pos c.ancho
  have hf : 1000*((escalaPeso h:ℝ)*escalaPeso h)+1000*antesCola P h (2*(k+1))*escalaPeso h+
      (parAntesCola P h (2*(k+1)):ℝ)*precioRetorno P h k ≤
      (precioRetorno P h (k+1):ℝ)*(escalaPeso h*escalaPeso h) := by
    exact_mod_cast redondear_retorno (P:=P) c.ancho k
  have hu' := mul_le_mul_of_nonneg_right (c.antes hw) he.le
  have hv' := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) (precioRetorno P h k))
  apply le_of_mul_le_mul_right _ (mul_pos he he)
  linarith only [hu',hv',hf]

#print axioms ColaPeso.coste_retorno
end Camaleonas
