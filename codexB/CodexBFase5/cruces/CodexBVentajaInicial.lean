import CodexBMenorPaso

/- Codex B · Un sumando y todas las pendientes. En cada paso
   del camino se sigue teniendo un compañero del mismo destino.
   Su paso está acotado inferiormente por el paso ganador. -/
namespace CodexBVentajaInicial
open Salidas Reinicios CodexBMenorPaso
attribute [local irreducible] T iterar peso
variable {z w m A y B d n C p : ℕ}

theorem par (e : 2*T y=y) {B : ℕ}
    (s : 3*A*z*B≤3^w*(3*A*T y+p*B)) :
    3*A*z*(2*B)≤3^w*(3*A*y+p*(2*B)) := calc
  _ = 2*(3*A*z*B) := by ring
  _ ≤ 2*(3^w*(3*A*T y+p*B)) := Nat.mul_le_mul_left _ s
  _ = 3^w*(3*A*(2*T y)+p*(2*B)) := by ring
  _ = _ := by rw [e]

theorem impar (e : 2*T y=3*y+1) (l : A≤B) (v : 2*C=3*B)
    (s : 3*A*z*C≤3^w*(3*A*T y+p*C)) :
    3*A*z*B≤3^w*(3*A*y+(1+p)*B) := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
  calc
    _ = 3*A*z*(3*B) := by ring
    _ = 2*(3*A*z*C) := by rw [←v];ring
    _ ≤ 2*(3^w*(3*A*T y+p*C)) := Nat.mul_le_mul_left _ s
    _ = 3^w*(3*A*(2*T y)+p*(2*C)) := by ring
    _ ≤ 3^w*(9*A*y+3*B+p*(3*B)) := by
      rw [e,v]
      apply Nat.mul_le_mul_left
      rw [show 3*A*(3*y+1)=9*A*y+3*A by ring]
      omega
    _ = _ := by ring

def ConTope (z w A d : ℕ) := ∀ y i, i≤d → iterar i y=z → peso i y≤w →
  A≤2^i*3^(w-peso i y)

theorem acotada (a : ConTope z w A d) (t : iterar d y=z) (s : peso d y≤w)
    (g : B=2^d*3^(w-peso d y)) :
    3*A*z*B≤3^w*(3*A*y+peso d y*B) := by
  induction d generalizing y B with
  | zero =>
    rw [iterar] at t
    rw [peso,pow_zero,one_mul,Nat.sub_zero] at g
    rw [peso,t,g]
    exact le_of_eq (by ring)
  | succ d ih =>
    have r : A≤B := by rw [g];exact a _ _ le_rfl t s
    rw [iterar] at t
    rw [peso] at g s ⊢
    let C := 2^d*3^(w-peso d (T y))
    have h := ih (B:=C) (fun v i l=>a v i (Nat.le_succ_of_le l)) t (by omega) rfl
    rcases Nat.mod_two_eq_zero_or_one y with b|b
    · rw [b,zero_add,pow_succ',mul_assoc] at g
      rw [b,zero_add,g]
      exact par (by rw [T,ite_eq_left b];omega) h
    rw [b,pow_succ',mul_assoc] at g
    rw [b]
    have u : 2*C=3*B := by
      unfold C
      rw [g,show w-peso d (T y)=1+(w-(1+peso d (T y))) by omega,pow_add]
      ring
    exact impar (by rw [T,ite_eq_right (by omega)];omega) r u h

theorem sin_tope (a : Barato z w A) : ConTope z w A d :=
  fun y i _ t s=>a y _ ⟨i,t,s,rfl⟩

theorem superior (a : Barato z w A) (t : iterar d y=z) (s : peso d y≤w)
    (g : B=2^d*3^(w-peso d y)) :
    3*A*z*B≤3^w*(3*A*y+peso d y*B) := acotada (sin_tope a) t s g

theorem margen (h : Ruta z w m A) (a : ConTope z w A d)
    (t : iterar d y=z) (s : peso d y≤w) (g : B=2^d*3^(w-peso d y)) :
    3*m*B≤3*A*y+peso d y*B := by
  have e := acotada a t s g
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^w)
  calc
    _ = 3*(3^w*m)*B := by ring
    _ ≤ 3*(A*z)*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (inferior h))
    _ = 3*A*z*B := by ring
    _ ≤ _ := e

theorem distancia (h : Elegida z w m A) (r : Ruta z w y B) :
    3*m*B≤3*A*y+w*B := by
  obtain ⟨d,t,s,g⟩ := r
  exact (margen h.1 (sin_tope h.2.1) t s g).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B s) _)

theorem ventaja (h : Elegida z w m A) (r : Ruta z w y B) : 3*m≤3*y+w := by
  apply Nat.le_of_mul_le_mul_right _ (positiva r)
  rw [add_mul]
  exact (distancia h r).trans (by
    rw [show 3*y*B=3*B*y by ring]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right y (Nat.mul_le_mul_left _ (h.2.1 _ _ r))) _)

theorem compara (h : Elegida z w m A) (r : Ruta z w y B)
    (g : w≤3*((B-A)*n)) : m+A*n≤y+B*n := by
  have u := ventaja h r
  have p := Nat.mul_le_mul_right n (h.2.1 _ _ r)
  rw [Nat.sub_mul] at g
  omega

theorem seguro (h : Elegida z w m A) (r : Ruta z w y B)
    (l : w≤3*n) : m+A*n≤y+B*n := by
  rcases (h.2.1 _ _ r).eq_or_lt with e|b
  · subst B
    exact Nat.add_le_add_right (h.2.2 _ r) _
  exact compara h r (l.trans (Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left n (by omega))))

end CodexBVentajaInicial
#print axioms CodexBVentajaInicial.acotada
#print axioms CodexBVentajaInicial.margen
#print axioms CodexBVentajaInicial.superior
#print axioms CodexBVentajaInicial.distancia
#print axioms CodexBVentajaInicial.ventaja
#print axioms CodexBVentajaInicial.compara
#print axioms CodexBVentajaInicial.seguro
