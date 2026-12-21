import CodexBMinimo

/- Codex B. A j y = 3^(peso j y) E_j(y). Sin división ni redondeo. -/
namespace CodexBEnergia
open Salidas Reinicios

def A : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, y => if iterar i y%2=0 then A i y + 2^i else 3*A i y

theorem siguiente (j x : Nat) :
    peso (j+1) x=peso j x + iterar j x%2 := by
  rw [IntervaloVisita.suma]
  simp [peso]

theorem identidad (j x : Nat) :
    2^j*(iterar j x+1) = 3^peso j x*(x+1)+A j x := by
  induction j with
  | zero => simp [iterar,peso,A]
  | succ j ih =>
    rw [sumar,siguiente,A,Nat.pow_succ 2,Nat.mul_assoc]
    change 2^j*(2*(T (iterar j x)+1))=_
    split
    next h =>
      have e : 2*(T (iterar j x)+1)=iterar j x+1+1 := by
        unfold T; split <;> omega
      rw [h,Nat.add_zero (peso j x),e,Nat.mul_add (2^j) (iterar j x+1),ih,Nat.mul_one,Nat.add_assoc]
    next h =>
      have e : 2*(T (iterar j x)+1)=3*(iterar j x+1) := by
        unfold T; split <;> omega
      rw [show iterar j x%2=1 by omega,e,Nat.pow_succ 3,
          Nat.mul_left_comm (2^j),ih,Nat.mul_add, Nat.mul_comm (3^peso j x) 3,
          Nat.mul_assoc 3]

/-- Cuánto puede aumentar R entre dos fechas, medido en la unidad de la última. -/
theorem incremento (i n x : Nat) :
    2^(i+n)+3^peso n (iterar i x)*A i x ≤
      3^peso n (iterar i x)*2^i + A (i+n) x := by
  induction n with
  | zero => simp [peso]
  | succ n ih =>
    rw [←Nat.add_assoc,siguiente,←sumar,A,Nat.pow_succ 2]
    split
    next h => rw [h,Nat.add_zero]; omega
    next h =>
      rw [show iterar (i+n) x%2=1 by omega,Nat.pow_succ 3,
          Nat.mul_comm (3^peso n (iterar i x)) 3,Nat.mul_assoc,Nat.mul_assoc]
      omega

theorem anchoBanda {h m : Nat} (r : m≤2^h) :
    3*(m-1)≤3^h := by
  suffices 3*(2^h-1)≤3^h by omega
  clear r
  cases h with
  | zero => decide
  | succ h =>
    induction h with
    | zero => decide
    | succ h ih =>
      rw [Nat.pow_succ 2 (h+1),Nat.pow_succ 3 (h+1)]
      have t : 2≤2^(h+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos h; omega
      omega

/-- Extremo inferior para el desplazamiento de banda. Equivale a
    E_(i+n) - R_(i+n) (m-1)/3^h >= E_i - R_i/3. -/
theorem franja {h m : Nat} (r : m≤2^h) (i n x : Nat) :
    3*(m-1)*2^(i+n)+3^h*(3*(3^peso n (iterar i x)*A i x)) ≤
    3^h*(3*A (i+n) x+3^peso n (iterar i x)*2^i) := by
  have mono : 3^peso n (iterar i x)*A i x≤A (i+n) x := by
    clear r
    induction n with
    | zero => simp [peso]
    | succ n ih =>
      rw [←Nat.add_assoc,siguiente,←sumar,A]
      split
      next a => rw [a,Nat.add_zero]; exact Nat.le_trans ih (Nat.le_add_right _ _)
      next a =>
        rw [show iterar (i+n) x%2=1 by omega,Nat.pow_succ 3,
            Nat.mul_comm (3^peso n (iterar i x)) 3,Nat.mul_assoc]
        omega
  have t:=Nat.mul_le_mul_right (2^(i+n)) (anchoBanda r)
  apply Nat.le_trans (Nat.add_le_add_right t _)
  rw [←Nat.mul_add]
  apply Nat.mul_le_mul_left
  have := incremento i n x
  omega

/-- Cota del número de pares en el pase de cualquier banda de la prueba. -/
theorem pares {x y h d W u : Nat} (a : 248≤W) (c : u≤16)
    (b : PrecioLibre.precio 389 (W+h) d (peso d y) x y)
    (p : peso d y≤W+h+u) : d≤peso d y+150 := by
  have t:=PrecioLibre.pares b p (PrecioLibre.dieciseis c)
  omega

/-- Cada par del visitante mínimo aporta como máximo medio precio.
    Versión entera para un prefijo de longitud i y un sufijo de longitud k. -/
theorem carga {j v u x V d y : Nat} (h : CodexBMinimo.minimo j v u x V d y)
    (i k : Nat) (e : i+k=d) :
    2*(2^j*(3^peso k (iterar i y)*A i y)) ≤ (i-peso i y)*(2^d*3^v) := by
  induction i generalizing k with
  | zero => simp [A]
  | succ i ih =>
    have f : i+(k+1)=d := by omega
    have a:=ih (k+1) f
    have g : iterar (i+1) y=T (iterar i y) := sumar i 1 y
    have q : peso (k+1) (iterar i y)=iterar i y%2+peso k (iterar (i+1) y) := by
      rw [g,peso]
    rw [q] at a
    rw [A,siguiente]
    split
    next b =>
      rw [b,Nat.zero_add] at a
      have p:=UltimoImpar.tope i y
      have c:=CodexBMinimo.recorta h (show 0<i+1 by omega) e
      have c':=Nat.mul_le_mul_left (2^(i+1)) c
      rw [←Nat.mul_assoc (2^(i+1)) (2^k),←Nat.pow_add,e,@Nat.pow_succ' 2 i] at c'
      rw [b,Nat.add_zero (peso i y),show i+1-peso i y=i-peso i y+1 by omega,
          Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
      apply Nat.add_le_add a
      apply Nat.le_trans (Nat.le_of_eq _) c'
      ac_rfl
    next b =>
      have r : iterar i y%2=1 := by omega
      rw [r,Nat.add_comm 1,Nat.pow_succ 3,Nat.mul_assoc (3^peso k (iterar (i+1) y))] at a
      rw [r,Nat.add_sub_add_right]
      exact a

theorem ventana {j v u x V d y : Nat} (h : CodexBMinimo.minimo j v u x V d y) :
    2*(2^j*A d y) ≤ (d-peso d y)*(2^d*3^v) := by
  simpa [peso] using carga h d 0 (Nat.add_zero d)

#print axioms ventana
#print axioms identidad
#print axioms incremento
#print axioms anchoBanda
#print axioms franja
#print axioms pares
end CodexBEnergia
