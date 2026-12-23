import CodexBSeisElevado

/- Codex B · Segunda prueba, candidato por candidato. En un
   desplazamiento de 6^D todos los pasos del visitante y el paso
   del origen son múltiplos de 2^d 3^(D−d), que es al menos 2^D.
   Esto separa las pendientes más que el término aditivo. -/
namespace CodexBTrasladaCita
open Salidas Reinicios CodexBTrazo CodexBPrecioTecho
attribute [local irreducible] T iterar peso
variable {x y z D i d n w p A B : ℕ}

def factor (D i d w p : ℕ) := 2^d*(3^(D-p+w)*2^(D-i))
def mueve (x i D d y n : ℕ) := y+factor D i d (peso i x) (peso d y)*n

theorem inicial (g : iterar d y=iterar i x)
    (s : 2^d*3^peso i x≤2^i*3^peso d y) : y<x+2^i := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^i*3^peso d y))
  calc
    _ = 2^i*(3^peso d y*y) := mul_assoc _ _ _
    _ ≤ 2^i*(2^d*iterar d y) := Nat.mul_le_mul_left _ (BasesPadres.cota _ _)
    _ = 2^d*(2^i*iterar i x) := by rw [g,mul_left_comm]
    _ < 2^d*(2^i*(iterar i x+1)) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)) (by positivity)
    _ ≤ 2^d*(3^peso i x*(x+2^(i-peso i x))) := Nat.mul_le_mul_left _ (RelojPar.altos _ _)
    _ ≤ 2^d*(3^peso i x*(x+2^i)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _))
    _ ≤ _ := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ s

theorem divide_ambos (l : d≤D) (q : p≤d) :
    2^d*3^(D-d)∣6^D ∧ 2^d*3^(D-d)∣factor D i d w p := by
  rw [show (6:ℕ)=2*3 by decide,mul_pow,factor]
  exact ⟨Nat.mul_dvd_mul (Nat.pow_dvd_pow _ l) (Nat.pow_dvd_pow _ (by omega)),
    Nat.mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega)) _)⟩

theorem brecha (l : d≤D) (a : 2^d*3^(D-d)∣A) (b : 2^d*3^(D-d)∣B) (v : A<B) :
    A+2^D≤B := by
  have s : 2^D≤2^d*3^(D-d) := by
    have g := Nat.mul_le_mul_left (2^d) (Nat.pow_le_pow_left (by decide : 2≤3) (D-d))
    rwa [←pow_add,Nat.add_sub_of_le l] at g
  have t := s.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt v) (Nat.dvd_sub b a))
  omega

theorem calcula (l : i≤D) (p₀ : p≤D) :
    factor D i d w p=2^d*3^w*(2^(D-i)*3^(D-p)) ∧
    6^D=2^i*3^p*(2^(D-i)*3^(D-p)) := by
  constructor
  · rw [factor,pow_add];ring
  rw [mul_mul_mul_comm,←pow_add,←pow_add,Nat.add_sub_of_le l,Nat.add_sub_of_le p₀,←mul_pow]
  rfl

theorem ventaja (s : y<x+2^D) (t : A+2^D≤B) (v : 0<n) :
    y+A*n<x+B*n := by
  have p := Nat.mul_le_mul_right n t
  have r := Nat.le_mul_of_pos_right (2^D) v
  rw [add_mul] at p
  omega

theorem orden (l : i≤D) (h : d≤D) (v : 0<n) (g : iterar d y=iterar i x) :
    mueve x i D d y n<x+6^D*n ↔ Mejora x i y d := by
  have q := cota d y
  obtain ⟨b,t⟩ := divide_ambos (i:=i) (w:=peso i x) h q
  obtain ⟨e,u⟩ := calcula (d:=d) (w:=peso i x) l (q.trans h)
  have p : 0<2^(D-i)*3^(D-peso d y) := by positivity
  unfold mueve Mejora
  rcases lt_trichotomy (2^d*3^peso i x) (2^i*3^peso d y) with a|a|a
  · have s := (inicial g a.le).trans_le (Nat.add_le_add_left
      (Nat.pow_le_pow_right (by decide) l) _)
    have f := brecha h t b (by rw [e,u];exact Nat.mul_lt_mul_of_pos_right a p)
    exact iff_of_true (ventaja s f v) (.inl a)
  · rw [e,u,a,lt_self_iff_false,eq_self,true_and,false_or,add_lt_add_iff_right]
  have s := (inicial g.symm a.le).trans_le (Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide) h) _)
  have f := brecha h b t (by rw [e,u];exact Nat.mul_lt_mul_of_pos_right a p)
  exact iff_of_false (ventaja s f v).not_gt (by omega)

end CodexBTrasladaCita
#print axioms CodexBTrasladaCita.inicial
#print axioms CodexBTrasladaCita.divide_ambos
#print axioms CodexBTrasladaCita.brecha
#print axioms CodexBTrasladaCita.calcula
#print axioms CodexBTrasladaCita.orden
