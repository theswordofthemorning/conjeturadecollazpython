import AmbasDos

/- Las mismas dos salidas usan sólo 2h−1 trits. El tiempo del visitante
   es 3h+1 y en las dos ramas se le resta una constante a 8^h u. -/
namespace FinalDos
open Salidas Reinicios HuellaPar
variable {h u E V x j A b C : ℕ}

def corto (h u : ℕ) := 8^(h+1)*u - 2^(h+3)
def largo (h u : ℕ) := 8^(h+1)*u - 5

theorem margen (h u : ℕ) (a : 1<h+u) (t : 1≤u) :
    2^(h+3)<8^(h+1)*u := by
  rw [show 8=2^3 by decide,←pow_mul]
  rcases h with _|h
  · norm_num
    omega
  · exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1<2)
      (show h+1+3<3*(h+1+1) by omega)) (Nat.le_mul_of_pos_right _ t)

theorem misma_escala (p : V+2=3^(2*h+1)*u) (a : 1<h+u) :
    0<corto h u ∧ corto h u<largo h u ∧
    V=3*iterar (3*(h+1)) (corto h u)+1 ∧
    iterar (3*(h+1)) (largo h u)=3*V+1 := by
  have t : 1≤u := by by_contra! g;rw [show u=0 by omega,mul_zero] at p;omega
  have r : 8≤2^(h+3) :=
    Nat.pow_le_pow_right (show 0<2 by decide) (show 3≤h+3 by omega)
  have s := margen h u a t
  have d : corto h u+2^(h+3)=2^(3*(h+1))*u := by
    rw [pow_mul]
    change _ = 8^(h+1)*u
    unfold corto;omega
  have e : largo h u+5=2^(3*(h+1))*u := by
    rw [pow_mul]
    change _ = 8^(h+1)*u
    unfold largo;omega
  have c : PuenteFases.referencia (2*h) 1=1 ∧ PuenteFases.peso (2*h) 1=2*h := by
    suffices ∀ i, PuenteFases.referencia i 1=1 ∧ PuenteFases.peso i 1=i from this _
    intro i
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      rw [(suma_ref _ 1 _).1,(suma_ref _ 1 _).2,ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  have w : PuenteFases.referencia (3*(h+1)) (2^(h+3))=1 ∧
      PuenteFases.peso (3*(h+1)) (2^(h+3))=2*h := by
    have q := dobles (h+3) 1
    rw [mul_one] at q
    rw [show 3*(h+1)=h+3+2*h by omega,(suma_ref _ _ _).1,(suma_ref _ _ _).2,q.1,q.2,c.1,c.2,
        zero_add]
    exact ⟨rfl,rfl⟩
  have l := PuenteFases.traslado _ _ _ _ (by positivity) d
  have m := PuenteFases.traslado _ _ _ _ (by decide : 0<5) e
  rw [w.1,w.2] at l
  rw [(ciclo_cinco (h+1)).1,(ciclo_cinco (h+1)).2,show 2*(h+1)=2*h+1+1 by omega,
      pow_succ',mul_assoc,←p] at m
  rw [pow_succ',mul_assoc,←l] at p
  rw [pow_mul] at e d
  change largo h u+5=8^(h+1)*u at e
  change corto h u+2^(h+3)=8^(h+1)*u at d
  omega

theorem doble (p : V+2=3^(2*h+1)*u) (a : 1<h+u) :
    let y := if V%2=0 then corto h u else largo h u
    0<y ∧ y≤largo h u ∧ iterar (3*(h+1)+1) y=T V := by
  obtain ⟨v,w,c,e⟩ := misma_escala p a
  intro y
  unfold y
  split
  · refine ⟨v,w.le,?_⟩
    rw [sumar]
    change T _ = T _
    unfold T;split_ifs <;> omega
  · refine ⟨by omega,le_rfl,?_⟩
    rw [sumar,e]
    change T _ = T _
    unfold T;split_ifs <;> omega

theorem cubre (p : iterar j x+2=3^(2*h+1)*u) (a : 1≤h)
    (q : iterar j x+2 ≤ C*x) (t : 8^(h+1)*C*b ≤ 3^(2*h+1)) (r : 1≤b) :
    ∃ y>0, y*b<x ∧ y<x ∧ iterar (3*(h+1)+1) y=iterar (j+1) x := by
  have z : 1≤u := by by_contra! g;rw [show u=0 by omega,mul_zero] at p;omega
  obtain ⟨v,w,e⟩ := doble p (by omega)
  have l : (8^(h+1)*u)*b ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^(2*h+1))
    calc
      _ = 8^(h+1)*(3^(2*h+1)*u)*b := by ring
      _ ≤ 8^(h+1)*(C*x)*b := by rw [←p];gcongr
      _ = (8^(h+1)*C*b)*x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ t
  have d := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (lt_of_le_of_lt w (show largo h u<8^(h+1)*u by
      unfold largo
      exact Nat.sub_lt (by positivity) (by decide))) r) l
  exact ⟨_,v,d,lt_of_le_of_lt (Nat.le_mul_of_pos_right _ r) d,by rw [sumar j];exact e⟩

#print axioms misma_escala
#print axioms doble
#print axioms cubre
end FinalDos
