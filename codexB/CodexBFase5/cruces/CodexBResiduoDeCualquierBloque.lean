import CodexBUltimoTipoSuficiente

/- Codex B · R248. Un bloque de d enlaces que termina en
   el tipo de sitio donde empezó. Todos sus regresos seguidos
   se leen a partir de un único número natural. -/
namespace CodexBResiduoDeCualquierBloque
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (tiempo cuenta avanza mantiene cotas)
open CodexBUltimoTipoSuficiente (Filas exacta afin)
open CodexBCongruenciaDeTramos (distancia)
open CodexBRepartoDirecto (entera exceso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w d x n : ℕ}
set_option maxHeartbeats 1700000

noncomputable def A (w d : ℕ) := 2^tiempo w d
noncomputable def C (w d : ℕ) := 3^cuenta w d
noncomputable def B (w d : ℕ) := exceso (tiempo w d) w

structure Vuelta (w d : ℕ) : Prop where
  sitio : Sitio w
  largo : 0<d
  vuelve : U^[d] w%9=w%9

noncomputable def marca (w d x : ℕ) := Nat.dist (A w d*x) (C w d*x+B w d)
def Copias (w d x : ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => Filas w x d ∧ Copias w d (U^[d] x) n

theorem mayor (p : Vuelta w d) : 1<A w d :=
  one_lt_pow₀ (by decide : 1<(2:ℕ)) (p.largo.trans_le (cotas _ _).1).ne'

theorem libre (w d : ℕ) : Nat.Coprime (A w d) (C w d) :=
  Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)

theorem sitio (p : Vuelta w d) (q : x%9=w%9) : Sitio x := by
  have t := p.sitio
  unfold Sitio at *
  omega

theorem modelo (w d : ℕ) : A w d*U^[d] w=C w d*w+B w d := by
  have t := entera (tiempo w d) w
  rw [avanza] at t
  exact t

theorem lee (p : Vuelta w d) (q : x%9=w%9) :
    Filas w x d ↔ A w d∣marca w d x := by
  have c : Nat.Coprime 9 (A w d) := Nat.Coprime.pow_right _ (by decide : Nat.Coprime 9 2)
  have a : C w d*w+B w d ≡ 0 [MOD A w d] := by
    rw [←modelo]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have b : A w d*x ≡ 0 [MOD A w d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  rw [exacta p.sitio (sitio p q),marca,←distancia]
  change w ≡ x [MOD 9*A w d] ↔ _
  rw [←Nat.modEq_and_modEq_iff_modEq_mul c]
  constructor
  · rintro ⟨_,t⟩
    exact (b.trans a.symm).trans ((t.mul_left _).add_right _)
  intro t
  exact ⟨Eq.symm q,Nat.ModEq.cancel_left_of_coprime (libre w d)
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) ((a.trans b.symm).trans t))⟩

theorem aplica (p : Vuelta w d) (q : x%9=w%9) (h : Filas w x d) :
    U^[d] x%9=w%9 ∧ A w d*U^[d] x=C w d*x+B w d := by
  have a : A w d*U^[d] x+C w d*w=A w d*U^[d] w+C w d*x := afin p.sitio (sitio p q) h
  rw [modelo] at a
  exact ⟨h.2.symm.trans p.vuelve,by omega⟩

theorem escala {a b c y : ℕ} (h : a*y=c*x+b) :
    a*Nat.dist (a*y) (c*y+b)=c*Nat.dist (a*x) (c*x+b) := by
  rw [←Nat.dist_mul_left,←Nat.dist_mul_left,
    show a*(a*y)=c*(a*x)+a*b by rw [h];ring,
    show a*(c*y+b)=c*(c*x+b)+a*b by rw [←h];ring]
  unfold Nat.dist
  omega

theorem paso (p : Vuelta w d) (q : x%9=w%9) (h : Filas w x d) (n : ℕ) :
    (A w d)^n∣marca w d (U^[d] x) ↔ (A w d)^(n+1)∣marca w d x := by
  have c := (libre w d).pow_left (n+1)
  have t : A w d*marca w d (U^[d] x)=C w d*marca w d x := escala (aplica p q h).2
  rw [←Nat.mul_dvd_mul_iff_left (Nat.zero_lt_of_lt (mayor p)),t,←pow_succ']
  exact ⟨c.dvd_of_dvd_mul_left,fun g=>dvd_mul_of_dvd_right g _⟩

theorem lee_todas (p : Vuelta w d) (q : x%9=w%9) (n : ℕ) :
    Copias w d x n ↔ (A w d)^n∣marca w d x := by
  induction n generalizing x with
  | zero => simp [Copias]
  | succ n ih =>
    rw [Copias]
    constructor
    · rintro ⟨h,t⟩
      exact (paso p q h n).mp ((ih (aplica p q h).1).mp t)
    intro t
    have a := (lee p q).mpr (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) t)
    exact ⟨a,(ih (aplica p q a).1).mpr ((paso p q a n).mpr t)⟩

theorem decide_ciclo (p : Vuelta w d) (q : x%9=w%9) :
    (∀ n, Copias w d x n) ↔ A w d*x=C w d*x+B w d := by
  constructor
  · intro t
    by_contra h
    have a : 0<marca w d x := Nat.dist_pos_of_ne h
    exact (Nat.lt_pow_self (mayor p)).not_ge (Nat.le_of_dvd a ((lee_todas p q _).mp (t _)))
  intro h n
  rw [lee_todas p q,marca,Nat.dist_eq_zero h]
  exact dvd_zero _

theorem ciclo (p : Vuelta w d) (q : x%9=w%9) :
    (∀ n, Copias w d x n) ↔ Filas w x d ∧ U^[d] x=x := by
  rw [decide_ciclo p q]
  constructor
  · intro h
    have g : Filas w x d := (lee p q).mpr (by rw [marca,Nat.dist_eq_zero h];exact dvd_zero _)
    exact ⟨g,Nat.mul_left_cancel (Nat.zero_lt_of_lt (mayor p)) ((aplica p q g).2.trans h.symm)⟩
  rintro ⟨h,t⟩
  have g := (aplica p q h).2
  rwa [t] at g

end CodexBResiduoDeCualquierBloque
#print axioms CodexBResiduoDeCualquierBloque.lee
#print axioms CodexBResiduoDeCualquierBloque.aplica
#print axioms CodexBResiduoDeCualquierBloque.escala
#print axioms CodexBResiduoDeCualquierBloque.paso
#print axioms CodexBResiduoDeCualquierBloque.lee_todas
#print axioms CodexBResiduoDeCualquierBloque.decide_ciclo
#print axioms CodexBResiduoDeCualquierBloque.ciclo

