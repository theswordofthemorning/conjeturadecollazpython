import CodexBListaCorta

/- Codex B · Normalización de cualquier enlace cerrado entre
   subfamilias del mismo padre. El índice lineal positivo sustituye
   la transformación afín por multiplicación y división exactas. -/
namespace CodexBIndiceDeVuelta
variable {A B u v t z w d : ℕ}

structure Datos (A B u v : ℕ) : Prop where
  dos : 1<A
  sube : A<B
  cop : A.Coprime B
  izq : u<A
  der : v<B
  libre : B*u<A*v

def L (A B u v t : ℕ) := (B-A)*t+(A*v-B*u)

theorem positivo (p : Datos A B u v) (t : ℕ) : 0<L A B u v t :=
  Nat.add_pos_right _ (Nat.sub_pos_of_lt p.libre)

theorem inyectivo (p : Datos A B u v) (e : L A B u v t=L A B u v z) : t=z :=
  Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt p.sube) (Nat.add_right_cancel e)

theorem unidades (p : Datos A B u v) :
    A.Coprime (B-A) ∧ B.Coprime (B-A) := by
  have a := (Nat.coprime_sub_self_right p.sube.le).mpr p.cop
  have b := Nat.coprime_self_add_left.mpr a
  rw [Nat.sub_add_cancel p.sube.le] at b
  exact ⟨a,b⟩

theorem balance (p : Datos A B u v) (t : ℕ) :
    L A B u v t+A*t+B*u=B*t+A*v := by
  have m := Nat.mul_le_mul_right t p.sube.le
  have := p.libre
  rw [L,Nat.sub_mul]
  omega

theorem residuos (p : Datos A B u v) : A∣L A B u v u ∧ B∣L A B u v v := by
  have h := balance p u
  have g := balance p v
  exact ⟨⟨v-u,by rw [Nat.mul_sub];omega⟩,⟨v-u,by rw [Nat.mul_sub];omega⟩⟩

theorem casilla (a : d.Coprime (B-A)) (b : w<d) (m : d∣L A B u v w) :
    d∣L A B u v t ↔ t%d=w := by
  have f := Nat.modEq_zero_iff_dvd.mpr m
  rw [←Nat.modEq_zero_iff_dvd]
  constructor
  · intro e
    have g := (e.trans f.symm).add_right_cancel' (A*v-B*u)
    exact Eq.trans (Nat.ModEq.cancel_left_of_coprime a g) (Nat.mod_eq_of_lt b)
  intro h
  have j : t ≡ w [MOD d] := Eq.trans h (Nat.mod_eq_of_lt b).symm
  exact ((j.mul_left (B-A)).add_right _).trans f

theorem derecha (p : Datos A B u v) (t : ℕ) :
    A∣L A B u v t ↔ t%A=u :=
  casilla (unidades p).1 p.izq (residuos p).1

theorem izquierda (p : Datos A B u v) (t : ℕ) :
    B∣L A B u v t ↔ t%B=v :=
  casilla (unidades p).2 p.der (residuos p).2

theorem reduce (p : Datos A B u v) (n : ℕ) :
    A*L A B u v (v+B*n)=B*L A B u v (u+A*n) := by
  have h := balance p u
  have g := balance p v
  have j : L A B u v u=A*(v-u) := by rw [Nat.mul_sub];omega
  have k : L A B u v v=B*(v-u) := by rw [Nat.mul_sub];omega
  have l (a b : ℕ) : L A B u v (a+b)=L A B u v a+(B-A)*b := by unfold L;ring
  rw [l,l u,j,k];ring

end CodexBIndiceDeVuelta
#print axioms CodexBIndiceDeVuelta.positivo
#print axioms CodexBIndiceDeVuelta.inyectivo
#print axioms CodexBIndiceDeVuelta.unidades
#print axioms CodexBIndiceDeVuelta.izquierda
#print axioms CodexBIndiceDeVuelta.derecha
#print axioms CodexBIndiceDeVuelta.reduce
