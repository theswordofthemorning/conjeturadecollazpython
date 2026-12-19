import RepartoInverso

/-!
  Conservamos el error de trasladar el origen en una unidad. El dominio
  final queda dentro de una banda de ancho independiente del origen.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 30000
variable {F : Finset ℕ} {R C X : ℕ}

structure Posicion (u x r e : ℕ) (A : ℝ) : Prop where
  digito : x%3=2
  camino : Trace u x r e
  izq : (3:ℝ)^r*x ≤ 2^e*u
  der : (2:ℝ)^e*(u+1:ℝ) ≤ 3^r*((x:ℝ)+(r+1:ℝ)*A)

theorem raiz (hu : u%3=2) : Posicion u u 0 0 1 :=
  ⟨hu,Trace.refl (by omega),by simp,by simp⟩

theorem Posicion.avance (p : Posicion u x r e A) (h : Rama x y j k) (hy : y%3=2) :
    Posicion u y (r+j) (e+k) (avanza j k A) := by
  have hj : (3:ℝ)^j*y ≤ 2^k*x := by exact_mod_cast h.abajo
  have hh : (2:ℝ)^k*x ≤ 3^j*((y:ℝ)+j) := by exact_mod_cast h.arriba
  have hb : (2:ℝ)^k*A ≤ 3^j*avanza j k A := by
    rw [mul_comm ((3:ℝ)^j)]
    exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have ha : (j:ℝ) ≤ j*avanza j k A :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (le_max_left _ _)
  refine ⟨hy,p.camino.trans h.camino,?_,?_⟩
  · calc
      _ = (3:ℝ)^r*(3^j*y) := by rw [pow_add,mul_assoc]
      _ ≤ 3^r*(2^k*x) := by gcongr
      _ = 2^k*(3^r*x) := by ring
      _ ≤ 2^k*(2^e*u) := mul_le_mul_of_nonneg_left p.izq (by positivity)
      _ = _ := by rw [pow_add];ring
  · rw [Nat.cast_add,pow_add,pow_add]
    calc
      _ = (2:ℝ)^k*(2^e*(u+1:ℝ)) := by ring
      _ ≤ 2^k*(3^r*((x:ℝ)+(r+1:ℝ)*A)) := mul_le_mul_of_nonneg_left p.der (by positivity)
      _ = 3^r*(2^k*x + (r+1:ℝ)*(2^k*A)) := by ring
      _ ≤ 3^r*(3^j*((y:ℝ)+j) + (r+1:ℝ)*(3^j*avanza j k A)) := by gcongr
      _ ≤ 3^r*(3^j*((y:ℝ)+j*avanza j k A) + (r+1:ℝ)*(3^j*avanza j k A)) := by gcongr
      _ = _ := by ring

structure Banda (u x r e X : ℕ) : Prop where
  digito : x%3=2
  camino : Trace u x r e
  izq : 3^r*x ≤ 2^e*u
  der : 2^e*(u+1) ≤ 3^r*(x+X)

theorem Posicion.banda (p : Posicion u x r e A) (h : (r+1:ℝ)*A ≤ X) :
    Banda u x r e X := by
  refine ⟨p.digito,p.camino,by exact_mod_cast p.izq,?_⟩
  have hu := p.der.trans (mul_le_mul_of_nonneg_left (add_le_add_right h (x:ℝ)) (by positivity))
  exact_mod_cast hu

theorem Banda.distancia (a : Banda u x r e X) (b : Banda u y r e X) :
    x < y+X := by
  apply Nat.lt_of_mul_lt_mul_left (a := 3^r)
  exact a.izq.trans_lt ((Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self u)
    (Nat.two_pow_pos e)).trans_le b.der)

theorem Banda.tiempo (p : Banda u x r e (2^H)) : e ≤ 2*r+H := by
  apply le_of_not_gt
  intro he
  have h : 2^e ≤ 3^r*2^H := by
    have ht := p.der
    rw [Nat.mul_succ,Nat.mul_add] at ht
    have := p.izq
    omega
  have hu : 3^r*2^H ≤ 2^(2*r+H) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  exact (Nat.pow_lt_pow_right (by decide : 1<2) he).not_ge (h.trans hu)

#print axioms Posicion.avance
#print axioms Posicion.banda
#print axioms Banda.distancia
#print axioms Banda.tiempo
end
end Ratón.Tronco
