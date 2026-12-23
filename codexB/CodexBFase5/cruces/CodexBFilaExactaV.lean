import CodexBBalanzaV

/- Codex B · Una palabra libre da exactamente una progresión
   binaria en el primer padre y una ternaria en el último.
   No quedan parejas sueltas fuera de esas dos progresiones. -/
namespace CodexBFilaExactaV
open CodexBArranque CodexBNudoDeV CodexBListaLibre CodexBBalanzaV
open CodexBAjusteEnlace CodexBLecturaDeLista
attribute [local irreducible] QuinceMenos.pendientes
variable {b h u v x y z r s : ℕ} {L : List ℕ}

theorem serie (p : u<2^b) (e : Balance b h u v x y) :
    ∃ n, x=u+2^b*n ∧ y=v+3^h*n := by
  have f : 3^h*x ≡ 3^h*u [MOD 2^b] := by
    unfold Balance at e
    exact Eq.trans (Nat.add_mul_mod_self_left (3^h*x) (2^b) v).symm
      ((congrArg (·%2^b) e.symm).trans (Nat.add_mul_mod_self_left _ _ _))
  have g : x ≡ u [MOD 2^b] :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)) f
  have a : x%2^b=u := Eq.trans g (Nat.mod_eq_of_lt p)
  let n := x/2^b
  have l : x=u+2^b*n := by rw [←a];exact (Nat.mod_add_div _ _).symm
  refine ⟨n,l,?_⟩
  rw [Balance,l,mul_add,add_assoc] at e
  have t := Nat.add_left_cancel e
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^b)
  rw [t];ring

def Exacta (s r : ℕ) (L : List ℕ) (u v : ℕ) :=
  u<2^B s L ∧ v<3^H r L ∧ ∀ i j, Tira s r L (P r i) (P s j) ↔
    ∃ n, i=u+2^B s L*n ∧ j=v+3^H r L*n

theorem completa (p : Padre r) (q : Padre s) (a : ∀ t∈L, Padre t) :
    ∃ u v, Exacta s r L u v := by
  obtain ⟨u,b,v,h,e⟩ := existe p q a
  have g : Tira s r L (P r u) (P s v) := by simpa only [mul_zero,add_zero] using e 0
  refine ⟨u,v,b,h,fun i j=>⟨fun f=>serie b (quita (tira g f)),?_⟩⟩
  rintro ⟨n,rfl,rfl⟩
  exact e _

theorem exacta_en (p : Exacta s r L u v) (n : ℕ) :
    Tira s r L (P r (u+2^B s L*n)) (P s (v+3^H r L*n)) :=
  (p.2.2 _ _).mpr ⟨n,rfl,rfl⟩

theorem unica (p : Exacta s r L u v) (q : Exacta s r L x y) : u=x ∧ v=y := by
  have g : Tira s r L (P r x) (P s y) :=
    by simpa only [mul_zero,add_zero] using exacta_en q 0
  obtain ⟨n,h,e⟩ := (p.2.2 _ _).mp g
  have f : x%2^B s L=u := by rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.1]
  have l : y%3^H r L=v := by rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.1]
  exact ⟨f.symm.trans (Nat.mod_eq_of_lt q.1),l.symm.trans (Nat.mod_eq_of_lt q.2.1)⟩

theorem desde (p : Exacta s r L u v) (i : ℕ) :
    (∃ y, Tira s r L (P r i) y) ↔ i%2^B s L=u := by
  constructor
  · rintro ⟨y,f⟩
    rw [origen (extremos f).2] at f
    obtain ⟨n,l,_⟩ := (p.2.2 _ _).mp f
    rw [l,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.1]
  intro h
  have e := exacta_en p (i/2^B s L)
  rw [←h,Nat.mod_add_div] at e
  exact ⟨_,e⟩

theorem hasta (p : Exacta s r L u v) (j : ℕ) :
    (∃ x, Tira s r L x (P s j)) ↔ j%3^H r L=v := by
  constructor
  · rintro ⟨x,f⟩
    rw [origen (extremos f).1] at f
    obtain ⟨n,_,l⟩ := (p.2.2 _ _).mp f
    rw [l,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.1]
  intro h
  have e := exacta_en p (j/3^H r L)
  rw [←h,Nat.mod_add_div] at e
  exact ⟨_,e⟩

end CodexBFilaExactaV
#print axioms CodexBFilaExactaV.completa
#print axioms CodexBFilaExactaV.unica
#print axioms CodexBFilaExactaV.desde
#print axioms CodexBFilaExactaV.hasta
