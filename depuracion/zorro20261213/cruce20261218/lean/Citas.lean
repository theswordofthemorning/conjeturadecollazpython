import DosPlazos
import SeparaFila

/-!
  Correspondencia exacta entre encuentros tempranos de relojes libres
  y certificados de una progresión binaria completa, en toda la ventana.
-/
namespace RelojesLibres
open Finset CollatzLocal CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power
open scoped Classical
variable {a b c d x y u i j : ℕ} {M z P Q : ℝ}
variable {E : ℝ}
open Filter Topology Auditoria Ritmo
variable {P Q : ℕ → Prop} {ε : ℝ}
open Fuse Fuse.Linear TresPistas Salidas
variable {p q : Pt} {k : ℕ}

theorem recorrido (i x : ℕ) : advance x i = iterar i x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [advance,Function.iterate_succ_apply,iterar]
    exact ih (T x)

theorem impares (i x : ℕ) : oddCount x i = Reinicios.peso i x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Reinicios.peso,Nat.add_comm i,Slide.joint,ih]
    simp only [oddCount,Function.iterate_zero_apply,zero_add]
    rfl

def Libre (k x : ℕ) (p q : Pt) :=
  ∃ i ≤ k, ∃ j ≤ k, advance (lift p x) i = advance (lift q x) j

def Firme (u : ℕ) (p : Pt) :=
  Reserva (holgura u) (3^p.1) p.2 u (lift p u)

theorem fijo (p : Pt) : Summable (costeQ (fun u => ¬ Firme u p)) := by
  simpa only [Admitido,Firme,lift,Nat.add_comm p.2] using pagado
    (by positivity : 0 < 3^p.1) p.2

theorem hasta (h : Temprano E u k) (hi : i ≤ k) : Temprano E u i := by
  unfold Temprano at h ⊢
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi)
    (by linarith only [drop_range.1] : 0≤drop)) _) h

theorem persiste (h : juntas i u p q) (hi : i ≤ k) : juntas k u p q := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold juntas at h ⊢
  rw [Parejas.concatena,Parejas.concatena,h]

theorem certifica_libre (hp : Firme u p) (hq : Firme u q)
    (hi : Temprano (holgura u) u i) (hj : Temprano (holgura u) u j)
    (he : advance (lift p u) i = advance (lift q u) j) :
    i=j ∧ Familia i u p q := by
  obtain ⟨h1,h2⟩ := juntos hp hq hi hj he
  subst j
  rw [impares,impares] at h2
  rw [recorrido,recorrido] at he
  exact ⟨rfl,familia_iff.mpr (exacta.mpr ⟨he,h2⟩)⟩

theorem equivalencia (hp : Firme u p) (hq : Firme u q)
    (hk : Temprano (holgura u) u k) : Libre k u p q ↔ Familia k u p q := by
  constructor
  · rintro ⟨i,hi,j,hj,he⟩
    have hc := (certifica_libre hp hq (hasta hk hi) (hasta hk hj) he).2
    exact certifica (persiste (familia_iff.mp hc) hi)
  intro h
  refine ⟨k,le_rfl,k,le_rfl,?_⟩
  rw [recorrido,recorrido]
  exact (exacta.mp (familia_iff.mp h)).1

def Vigentes (s : Finset Pt) (u : ℕ) :=
  ∀ p ∈ s, ∀ q ∈ s, ∀ k, Temprano (holgura u) u k →
    (Libre k u p q ↔ Familia k u p q)

theorem ventana (s : Finset Pt) :
    Summable (costeQ (fun u => ¬Vigentes s u)) := by
  refine suma_subconjunto ?_ (finita s fijo)
  intro u hu
  by_contra! h
  exact hu (fun p hp q hq _ hk => equivalencia (h _ hp) (h _ hq) hk)

#print axioms recorrido
#print axioms impares
#print axioms fijo
#print axioms persiste
#print axioms certifica_libre
#print axioms equivalencia
#print axioms ventana
end RelojesLibres
