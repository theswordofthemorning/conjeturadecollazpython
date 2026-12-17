/- Cota para la longitud de cualquier tramo de valores distintos
   y menores que 2^(8k). Se cuenta cada desplazamiento por separado. -/
import ContraccionParidades
namespace LongitudAcotada
open Salidas PalabrasExcursion TiempoTecho MasaParidades SumaParidades
variable {k x n l : Nat}

def Distintos (x l : Nat) :=
  ∀ i j, i<j → j<l → iterar i x≠iterar j x

def corto (x : Nat) := if x<256 then 1 else 0
def bloque (k : Nat) := 128*(8*k)
def limite (k : Nat) := 128*8^(8*k)/umbral k+257*bloque k

theorem pocos (n : Nat) : suma corto n≤256 := by
  have e (m : Nat) : suma corto m=min m 256 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [suma,ih,corto]; split <;> omega
  rw [e]; omega

theorem ventanasT (f : Nat → Nat) (u : Nat → Nat) (h b : Nat)
    (v : ∀ j, j<h → u j≤b)
    (p : ∀ i, i<l+b → iterar i x<n) (q : Distintos x (l+b)) :
    suma (fun i => suma (fun j => f (iterar (i+u j) x)) h) l ≤ h*suma f n := by
  refine ventanas (fun i j => f (iterar (i+u j) x)) _ ?_
  intro j t
  have := v j t
  exact inyectiva (g:=fun i => iterar (i+u j) x) f
    (fun i a => p _ (by omega)) (fun i a r e => q _ _ (by omega) (by omega))

theorem cubrir (g : 0<x) (a : x<2^(8*k)) :
    umbral k ≤ suma (fun j => peso (8*k) (iterar (j*(8*k)) x)) 128+
      umbral k*suma (fun j => corto (iterar j x)) (bloque k) := by
  by_cases p : ∃ j, j<bloque k ∧ iterar j x<256
  · obtain ⟨j,v,t⟩ := p
    have w := termino (fun i => corto (iterar i x)) v
    change corto (iterar j x)≤_ at w
    rw [corto,if_pos t] at w
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ w) (Nat.le_add_left _ _)
  have o : ∀ j, j<128*(8*k) → 256≤iterar j x :=
    fun j v => Nat.le_of_not_lt (fun u => p ⟨j,v,u⟩)
  obtain ⟨j,v,t⟩ := ContraccionParidades.precisa g a o
  have h := alto _ (Nat.le_of_lt t)
  exact Nat.le_trans (Nat.le_trans h (termino (fun i => peso (8*k) (iterar (i*(8*k)) x)) v))
    (Nat.le_add_right _ _)

theorem presupuesto (g : 0<x)
    (p : ∀ i, i<l+bloque k → iterar i x<2^(8*k)) (q : Distintos x (l+bloque k)) :
    l*umbral k≤128*8^(8*k)+umbral k*(bloque k*256) := by
  let A (i : Nat) := suma (fun j => peso (8*k) (iterar (i+j*(8*k)) x)) 128
  let B (i : Nat) := suma (fun j => corto (iterar (i+j) x)) (bloque k)
  have a : suma A l≤128*8^(8*k) := by
    have u := ventanasT (peso (8*k)) (fun j => j*(8*k)) 128 (bloque k)
      (fun j t => Nat.mul_le_mul_right _ (Nat.le_of_lt t)) p q
    have w := total (8*k) 0 1 (by decide)
    simp only [Nat.one_mul,Nat.zero_add] at w
    rw [w] at u
    exact u
  have b : suma B l≤bloque k*256 :=
    Nat.le_trans (ventanasT corto id (bloque k) (bloque k) (fun _ t => Nat.le_of_lt t) p q)
      (Nat.mul_le_mul_left _ (pocos _))
  have e : l*umbral k≤suma (fun i => A i+umbral k*B i) l := by
    apply inferior
    intro i t
    have h := cubrir (TerminalesHuella.positivo g i) (p i (by omega))
    unfold A B
    simp only [sumar i]
    exact h
  rw [adicion,veces] at e
  exact Nat.le_trans e (Nat.add_le_add a (Nat.mul_le_mul_left _ b))

theorem longitud (g : 0<x) (p : ∀ i, i<n → iterar i x<2^(8*k))
    (q : Distintos x n) : n≤limite k := by
  by_cases u : bloque k≤n
  · obtain ⟨b,e⟩ := Nat.exists_eq_add_of_le u
    rw [Nat.add_comm] at e
    subst n
    have v := presupuesto g p q
    have a : 0<umbral k := Nat.pow_pos (by decide)
    have h : (b-bloque k*256)*umbral k≤128*8^(8*k) := by
      rw [Nat.sub_mul,Nat.mul_comm (bloque k*256)]
      omega
    have := (Nat.le_div_iff_mul_le a).mpr h
    unfold limite
    omega
  unfold limite
  have := Nat.zero_le (128*8^(8*k)/umbral k)
  omega

end LongitudAcotada
#print axioms LongitudAcotada.cubrir
#print axioms LongitudAcotada.presupuesto
#print axioms LongitudAcotada.longitud
