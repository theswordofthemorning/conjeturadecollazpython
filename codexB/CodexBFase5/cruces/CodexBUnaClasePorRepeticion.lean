import CodexBResiduoDeCualquierBloque

/- Codex B · R249. Cada número de copias seguidas fija una
   sola clase en el parámetro binario. Se pueden reservar
   previamente todos los tritos y cualquier módulo impar. -/
namespace CodexBUnaClasePorRepeticion
open CodexBResiduoDeCualquierBloque (Vuelta A B C mayor libre marca Copias lee_todas)
open CodexBCongruenciaDeTramos (distancia)
open CodexBDosOrdenesUnPeso (fija)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w d n x y M : ℕ}
set_option maxHeartbeats 1600000

theorem coeficiente (p : Vuelta w d) (n : ℕ) :
    ∃ D, Nat.Coprime (A w d^n) D ∧ ∀ x, x%9=w%9 →
      (Copias w d x n ↔ D*x+B w d ≡ 0 [MOD A w d^n]) := by
  let D := C w d+(A w d^n-1)*A w d
  have l : 0<A w d := Nat.zero_lt_of_lt (mayor p)
  have h : A w d+D=C w d+A w d^n*A w d := by
    unfold D
    have h := Nat.le_mul_of_pos_left (A w d) (pow_pos l n)
    rw [Nat.sub_mul,one_mul]
    omega
  have t : A w d+D ≡ C w d [MOD A w d^n] := by
    rw [h];exact Nat.add_mul_mod_self_left _ _ _
  refine ⟨D,((Nat.coprime_add_mul_right_right ..).mpr (libre w d)).pow_left _,?_⟩
  intro z q
  rw [lee_todas p q,marca,←distancia]
  have a := (t.mul_right z).add_right (B w d)
  rw [add_mul,add_assoc] at a
  constructor
  · intro g
    have f := a.trans g.symm
    exact Nat.ModEq.add_left_cancel' (A w d*z) (by rw [add_zero];exact f)
  intro g
  have f := g.add_left (A w d*z)
  rw [add_zero] at f
  exact f.symm.trans a

theorem una (p : Vuelta w d) (q : x%9=w%9) (r : y%9=w%9) (h : Copias w d x n) :
    Copias w d y n ↔ x ≡ y [MOD 9*A w d^n] := by
  obtain ⟨D,c,t⟩ := coeficiente p n
  have u := (t x q).mp h
  have a : Nat.Coprime 9 (A w d^n) :=
    ((by decide : Nat.Coprime 9 2).pow_right _).pow_right _
  rw [←Nat.modEq_and_modEq_iff_modEq_mul a,t y r]
  constructor
  · intro g
    exact ⟨q.trans r.symm,Nat.ModEq.cancel_left_of_coprime c
      (Nat.ModEq.add_right_cancel' _ (u.trans g.symm))⟩
  exact fun g=>((g.2.mul_left D).add_right _).symm.trans u

theorem libre_impar (o : Nat.Coprime 2 M) (w d : ℕ) : Nat.Coprime (A w d) (9*M) :=
  ((by decide : Nat.Coprime 2 9).mul_right o).pow_left _

theorem construye (p : Vuelta w d) (q : x%9=w%9) (o : Nat.Coprime 2 M) (n : ℕ) :
    ∃ j<A w d^n, Copias w d (x+9*M*j) n := by
  obtain ⟨D,c,t⟩ := coeficiente p n
  have l : 0<A w d := Nat.zero_lt_of_lt (mayor p)
  obtain ⟨j,r,h⟩ := fija (q:=A w d^n) (by positivity)
    (c.mul_right ((libre_impar o w d).pow_left n)).symm (D*x+B w d) 0
  have u : (x+9*M*j)%9=w%9 := by rw [mul_assoc,Nat.add_mul_mod_self_left,q]
  refine ⟨j,r,(t _ u).mpr ?_⟩
  rw [show D*(x+9*M*j)+B w d=D*(9*M)*j+(D*x+B w d) by ring];exact h

theorem parametro (p : Vuelta w d) (q : x%9=w%9) (o : Nat.Coprime 2 M)
    {i : ℕ} (h : Copias w d (x+9*M*i) n) (j : ℕ) :
    Copias w d (x+9*M*j) n ↔ i ≡ j [MOD A w d^n] := by
  have u (k : ℕ) : (x+9*M*k)%9=w%9 := by rw [mul_assoc,Nat.add_mul_mod_self_left,q]
  rw [una p (u i) (u j) h]
  constructor
  · intro t
    exact Nat.ModEq.cancel_left_of_coprime ((libre_impar o w d).pow_left n)
      (Nat.ModEq.of_mul_left 9 (Nat.ModEq.add_left_cancel' x t))
  intro t
  rw [mul_assoc 9,mul_assoc 9]
  exact ((t.mul_left M).mul_left' 9).add_left x

theorem indice (p : Vuelta w d) (q : x%9=w%9) (o : Nat.Coprime 2 M) (n : ℕ) :
    ∃! j, j<A w d^n ∧ Copias w d (x+9*M*j) n := by
  obtain ⟨j,l,h⟩ := construye p q o n
  refine ⟨j,⟨l,h⟩,?_⟩
  rintro k ⟨s,t⟩
  have b := (parametro p q o h k).mp t
  unfold Nat.ModEq at b
  rw [Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt s] at b
  exact b.symm

end CodexBUnaClasePorRepeticion
#print axioms CodexBUnaClasePorRepeticion.coeficiente
#print axioms CodexBUnaClasePorRepeticion.una
#print axioms CodexBUnaClasePorRepeticion.construye
#print axioms CodexBUnaClasePorRepeticion.parametro
#print axioms CodexBUnaClasePorRepeticion.indice

