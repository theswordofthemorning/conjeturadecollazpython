/- k es el saldo de diferencias menos el peso de llegada. Antes
   de la cola, k es natural y tiene la paridad del peso actual. -/
import SaldoCierre
namespace Camaleonas
open Salidas TresUnos Real

def topeCierre (P h k : ℕ) := min (min k (2*P-k)) (h-(h+k)%2)

def precioCierre (P h : ℕ) : ℕ → ℕ
  | 0 => 1000
  | k+1 =>
    let e := escalaPeso h
    1000 + (razonPeso h (topeCierre P h (k+1))*precioCierre P h k+(e-1))/e

variable {P h k p x n r : ℕ}

theorem precio_cierre (hh : 0<h) (P k : ℕ) :
    1000*escalaPeso h+razonPeso h (topeCierre P h (k+1))*precioCierre P h k ≤
    precioCierre P h (k+1)*escalaPeso h := by
  let e := escalaPeso h
  let a := razonPeso h (topeCierre P h (k+1))*precioCierre P h k
  have hb : 0<e := escala_pos hh
  have he := Nat.mod_add_div (a+(e-1)) e
  have hl := Nat.mod_lt (a+(e-1)) hb
  rw [mul_comm e] at he
  rw [precioCierre,add_mul]
  exact Nat.add_le_add_left (show a≤(a+(e-1))/e*e by omega) _

theorem precio_cierre_mono (P : ℕ) (hh : 0<h) : Monotone (precioCierre P h) := by
  apply monotone_nat_of_le_succ
  intro k
  apply Nat.le_of_mul_le_mul_right _ (escala_pos hh)
  have hd := precio_cierre hh P k
  have ht : escalaPeso h ≤ razonPeso h (topeCierre P h (k+1)) := le_max_left _ _
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ ht).trans ((Nat.le_add_left _ _).trans hd)

theorem precio_cierre_real (hh : 0<h) (hw : p≤topeCierre P h (k+1)) :
    1000+(precioCierre P h k:ℝ)*factorVentana h p≤precioCierre P h (k+1) := by
  have he : (0:ℝ)<escalaPeso h := by exact_mod_cast escala_pos hh
  have hf : 1000*(escalaPeso h:ℝ)+(razonPeso h (topeCierre P h (k+1)):ℝ)*precioCierre P h k ≤
      (precioCierre P h (k+1):ℝ)*escalaPeso h := by exact_mod_cast precio_cierre hh P k
  have hu := mul_le_mul_of_nonneg_right (factor_directo hh hw) (Nat.cast_nonneg (α:=ℝ) (precioCierre P h k))
  apply le_of_mul_le_mul_right _ he
  linarith only [hu,hf]

theorem ColaPeso.paso_cierre (c : ColaPeso P h x n r) (hd : desacuerdos n x (iterar h x)≠0) :
    ∃ u, u≤n ∧ (u:ℝ)≤alturaMovil h x ∧
      alturaMovil h (iterar u x) ≤ factorVentana h (peso h x)*alturaMovil h x ∧
      (peso h x+1=peso h (iterar u x) ∨ peso h (iterar u x)+1=peso h x) ∧
      ColaPeso P h (iterar u x) (n-u) (r-1) := by
  obtain ⟨i,hi,hz,he⟩ := elegir_primero (Nat.pos_of_ne_zero hd)
  obtain ⟨hu,hv⟩ := cierra_tramo c.ancho c.tope c.piso c.separadas hz
  have hs := c.quedan
  have h1 := c.primero
  have h2 := c.saldo
  have hw := peso_trasladado h (i+1) x
  have ht := desacuerdos_suma (i+1) (n-(i+1)) x (iterar h x)
  rw [Nat.add_sub_of_le hi,he,←sumar,add_comm h (i+1),sumar (i+1) h] at ht
  unfold desacuerdos at he
  refine ⟨i+1,hi,hu,hv,by omega,c.ancho,c.tope,c.piso.avanzar _,?_,?_,by omega,by omega,by omega⟩
  · rw [←sumar,Nat.add_sub_of_le hi]
    exact c.distinta
  rw [←sumar,Nat.add_sub_of_le hi]
  exact c.ultimo

theorem cortar_cierre {u : ℕ} (hu : u≤n) :
    netoCierre h n x=u+netoCierre h (n-u) (iterar u x) := by
  unfold netoCierre
  rw [←sumar,Nat.add_sub_of_le hu,Nat.cast_sub hu]
  ring

#print axioms precio_cierre_real
#print axioms ColaPeso.paso_cierre
end Camaleonas
