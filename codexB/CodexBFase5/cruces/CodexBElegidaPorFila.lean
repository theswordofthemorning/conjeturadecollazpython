import CodexBDistanciaPasos

/- Codex B · La misma fórmula da el mínimo puntual desde n=1.
   Una posible diferencia con el primer valor sólo puede ocurrir
   en el primer bloque de 3^w destinos. -/
namespace CodexBElegidaPorFila
open Salidas Reinicios CodexBDistanciaPotencias CodexBMenorPaso CodexBResiduoTrazo
attribute [local irreducible] T iterar peso
variable {z w m A y B d n t u : ℕ}

theorem estricta (s : Separa w) (h : Elegida z w m A) (r : Ruta z w y B)
    (p : 0<n) (v : A<B) : m+A*n<y+B*n := by
  have g := CodexBVentajaInicial.ventaja h r
  have e := CodexBDistanciaPasos.distancia s h.1 r v
  have u := e.trans_le (Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right (B-A) p))
  have l := Nat.mul_le_mul_right n v.le
  rw [Nat.sub_mul] at u
  omega

theorem punto (s : Separa w) (h : Elegida z w m A) (r : Ruta z w y B) (p : 0<n) :
    m+A*n<y+B*n ∨ (m=y ∧ A=B) := by
  rcases (h.2.1 _ _ r).eq_or_lt with e|e
  · subst B
    rcases (h.2.2 _ r).eq_or_lt with v|v
    · exact .inr ⟨v,rfl⟩
    exact .inl (Nat.add_lt_add_right v _)
  exact .inl (estricta s h r p e)

theorem sube (g : Ruta z w y B) (t : ℕ) : Ruta (z+3^w*t) w (y+B*t) B := by
  obtain ⟨d,u,p,e⟩ := g
  rw [e,mul_assoc]
  obtain ⟨a,b⟩ := alzar d y (3^(w-peso d y)*t)
  refine ⟨d,?_,b.trans_le p,by rw [b]⟩
  rw [a,u,←mul_assoc,←pow_add,Nat.add_sub_of_le p]

theorem baja (g : Ruta (z+3^w*t) w u B) : ∃ y, u=y+B*t ∧ Ruta z w y B := by
  obtain ⟨d,r,p,e⟩ := g
  have s : B*t≤u := by
    by_contra! l
    rw [e,mul_assoc] at l
    have v := tamano l
    rw [r,←mul_assoc,←pow_add,Nat.add_sub_of_le p] at v
    omega
  obtain ⟨y,f⟩ := Nat.exists_eq_add_of_le s
  rw [add_comm] at f
  have a : u=y+2^d*(3^(w-peso d u)*t) := by rw [←mul_assoc,←e];exact f
  obtain ⟨v,b⟩ := alzar d y (3^(w-peso d u)*t)
  rw [←a] at v b
  rw [←b,←mul_assoc,←pow_add,Nat.add_sub_of_le p,r] at v
  exact ⟨y,f,d,(Nat.add_right_cancel v).symm,b ▸ p,by rw [←b,e]⟩

theorem elige (h : Elegida z w m A) (t : ℕ) : Elegida (z+3^w*t) w (m+A*t) A := by
  refine ⟨sube h.1 t,?_,?_⟩
  · intro y B g
    obtain ⟨x,_,p⟩ := baja g
    exact h.2.1 _ _ p
  intro y g
  obtain ⟨x,rfl,p⟩ := baja g
  exact Nat.add_le_add_right (h.2.2 _ p) _

theorem minimo (s : Separa w) (l : 3^w≤z) (h : Elegida z w m A) (g : Ruta z w y B) :
    m<y ∨ (m=y ∧ A=B) := by
  obtain ⟨u,p⟩ := Nat.exists_eq_add_of_le l
  rw [add_comm] at p
  have b : z=u+3^w*1 := by rw [mul_one];exact p
  obtain ⟨x,C,f⟩ := existe u w
  rw [b] at h g
  obtain ⟨v,rfl,r⟩ := baja g
  obtain ⟨rfl,rfl⟩ := unica h (elige f 1)
  rcases punto (n:=1) s f r (by decide) with h|⟨rfl,rfl⟩
  · exact .inl h
  exact .inr ⟨rfl,rfl⟩

end CodexBElegidaPorFila
#print axioms CodexBElegidaPorFila.estricta
#print axioms CodexBElegidaPorFila.punto
#print axioms CodexBElegidaPorFila.sube
#print axioms CodexBElegidaPorFila.baja
#print axioms CodexBElegidaPorFila.elige
#print axioms CodexBElegidaPorFila.minimo
