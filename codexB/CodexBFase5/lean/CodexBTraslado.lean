import CodexBMaximo

/- Codex B · Levantar todos los caminos cortos de un extremo p a la vez.
   El orden de las entradas se conserva, incluso con relojes diferentes. -/
namespace CodexBTraslado
open Salidas Reinicios PrecioCamino
variable {p H k i j x y z u v : ℕ}

def paso (H i x : ℕ) := 2^i*3^(H-peso i x)
def Par (p H k x u : ℕ) : Prop :=
  ∃ i, i≤H ∧ iterar i x=p ∧ u=x+paso H i x*k

theorem cuenta (l : i≤H) (x : ℕ) :
    3^peso i x * paso H i x=2^i*3^H := by
  rw [paso,mul_left_comm,←pow_add,Nat.add_sub_of_le ((Cota.tope i x).trans l)]

theorem sube (l : i≤H) (x k : ℕ) :
    iterar i (x+paso H i x*k)=iterar i x+3^H*k ∧
    peso i (x+paso H i x*k)=peso i x := by
  unfold paso
  rw [mul_assoc]
  have u := alzar i x (3^(H-peso i x)*k)
  rw [←mul_assoc (3^peso i x),←pow_add,Nat.add_sub_of_le ((Cota.tope i x).trans l)] at u
  exact u

theorem baja (b : 3^(H+H)<p) (l : i≤H) (e : iterar i u=p+3^H*k) :
    ∃ x, iterar i x=p ∧ u=x+paso H i x*k := by
  have d : 3^i<p := (Nat.pow_le_pow_right (by decide) (by omega : i≤H+H)).trans_lt b
  have a := CodexBMaximo.techo i u
  rw [e,bruto] at a
  have g : paso H i u*k≤u := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<3^peso i u by positivity)
    rw [←mul_assoc,cuenta l]
    have h := Nat.le_mul_of_pos_left p (show 0<2^i by positivity)
    linarith only [a,h,d,Nat.zero_le (2^i)]
  obtain ⟨x,t⟩ := Nat.exists_eq_add_of_le g
  rw [add_comm] at t
  let r := 3^(H-peso i u)*k
  have f : u=x+2^i*r := by unfold r;rw [←mul_assoc];exact t
  have w : peso i u=peso i x := by
    conv => lhs; rw [f]
    exact (alzar i x r).2
  rw [paso,w] at t
  change u=x+paso H i x*k at t
  rw [t,(sube l _ _).1] at e
  exact ⟨x,Nat.add_right_cancel e,t⟩

theorem orden_paso (b : 3^(H+H)<p) (l : i≤H) (r : j≤H)
    (a : iterar i x=p) (c : iterar j y=p) (m : x≤y) :
    paso H i x ≤ paso H j y := by
  have s := CodexBMaximo.techo i x
  rw [a,bruto] at s
  have t := BasesPadres.cota j y
  rw [c] at t
  have h : 3^peso j y*3^i<p := by
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (Nat.add_le_add ((Cota.tope _ _).trans r) l)).trans_lt b
  have v : 3^peso j y*2^i ≤ 3^peso i x*2^j := by
    by_contra! q
    have w := Nat.mul_le_mul_right p q
    linarith only [h,w,Nat.mul_le_mul_left (3^peso j y) s,
      Nat.mul_le_mul_left (3^peso i x) t,
      Nat.mul_le_mul_left (3^peso i x*3^peso j y) m,
      Nat.zero_le (3^peso j y*2^i)]
  apply Nat.le_of_mul_le_mul_left _ (show 0<3^peso j y*3^peso i x by positivity)
  rw [mul_assoc,cuenta l,mul_comm (3^peso j y) (3^peso i x),mul_assoc _ _ (paso H j y),
      cuenta r,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul_right _ v

theorem orden (b : 3^(H+H)<p) (a : Par p H k x u) (c : Par p H k y v) :
    u≤v ↔ x≤y := by
  rcases a with ⟨i,l,f,rfl⟩
  rcases c with ⟨j,r,g,rfl⟩
  refine ⟨fun t=>?_,fun t=>Nat.add_le_add t (Nat.mul_le_mul_right k (orden_paso b l r f g t))⟩
  by_contra! h
  have := Nat.mul_le_mul_right k (orden_paso b r l g f h.le)
  omega

theorem igual (b : 3^(H+H)<p) (a : Par p H k x u) (c : Par p H k y v) :
    u=v ↔ x=y := by
  have := orden b a c
  have := orden b c a
  omega

theorem cima (p H k : ℕ) : Par p H k p (p+3^H*k) :=
  ⟨0,Nat.zero_le _,rfl,by simp [paso,peso]⟩

theorem avanza (l : i+1≤H) (x k : ℕ) :
    T (x+paso H (i+1) x*k)=T x+paso H i (T x)*k := by
  have q := (alzar 1 x (2^i*3^(H-peso (i+1) x)*k)).1
  have w : peso 1 x=x%2 := by simp [peso]
  have h : x%2+(H-peso (i+1) x)=H-peso i (T x) := by
    have t := Cota.tope (i+1) x
    rw [peso] at t ⊢
    omega
  change T (x+2^1*_)=T x+3^peso 1 x*_ at q
  rw [w,←mul_assoc (3^_),mul_left_comm _ (2^i),←pow_add,h] at q
  unfold paso
  rw [pow_succ',mul_assoc,mul_assoc]
  simpa only [pow_one,mul_assoc] using q

end CodexBTraslado

#print axioms CodexBTraslado.sube
#print axioms CodexBTraslado.baja
#print axioms CodexBTraslado.orden_paso
#print axioms CodexBTraslado.orden
#print axioms CodexBTraslado.avanza
