import CodexBAvocetasCopias

/- Codex B · R644 · Avocetas. Se calcula desde qué copia toda excepción para un margen fijo vuelve a repetirse. -/
namespace CodexBAvocetasCorte
open Salidas (T iterar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias
attribute [local irreducible] Salidas.T Salidas.iterar

def corte (h x y : ℕ) := h + Nat.log 2 (max x y)
def Separados (x y : ℕ) := ∀ k, 2^k*x≠y ∧ 2^k*y≠x
def Primero (h x y : ℕ) := Cita h x y ∧ ∀ t<h, ¬Cita t x y

variable {x y z h k r s H : ℕ}

theorem sube (h x : ℕ) : iterar h x ≤ 2^h*x := by
  induction h generalizing x with
  | zero => simp [iterar]
  | succ h ih =>
    have t : T x ≤ 2*x := by unfold T;split <;> omega
    rw [iterar,Nat.pow_succ,mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ t)

theorem exponente (p : 0<x) (u : y≤z) (t : 2^k*x=iterar h y) :
    k ≤ h + Nat.log 2 z := by
  have e : 2^k<2^(h+(Nat.log 2 z+1)) := calc
    _ ≤ 2^k*x := Nat.le_mul_of_pos_right _ p
    _ = iterar h y := t
    _ ≤ 2^h*y := sube ..
    _ < 2^h*2^(Nat.log 2 z+1) := Nat.mul_lt_mul_of_pos_left
      (u.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) z)) (by positivity)
    _ = _ := (pow_add ..).symm
  rw [←add_assoc] at e
  by_contra! t
  exact e.not_ge (Nat.pow_le_pow_right (by decide) t)

theorem traslado (p : 0<x) (u : y≤z) (l : h+Nat.log 2 z≤s)
    (t : Anterior r x (iterar h y)) : Anterior s x (iterar h y) := by
  obtain ⟨k,v,_,e⟩ := t
  exact ⟨k,v,(exponente p u e).trans l,e⟩

theorem incluye (p : 0<x) (q : 0<y) (u : corte h x y≤s)
    (e : Cita (r+h) (2^r*x) (2^r*y)) : Cita (s+h) (2^s*x) (2^s*y) := by
  rw [formula] at e ⊢
  exact e.imp_right (Or.imp (traslado p (le_max_right ..) u) (traslado q (le_max_left ..) u))

theorem repite (p : 0<x) (q : 0<y) (u : corte h x y≤s) (v : corte h x y≤r) :
    Cita (r+h) (2^r*x) (2^r*y) ↔ Cita (s+h) (2^s*x) (2^s*y) :=
  ⟨incluye p q u,incluye p q v⟩

theorem distintos (t : Separados x y) (u : h≤r) : ¬Cita h (2^r*x) (2^r*y) := by
  rintro ⟨i,g,j,l,e⟩
  rw [antes (g.trans u),antes (l.trans u)] at e
  rcases le_total (r-i) (r-j) with a|a
  · obtain ⟨k,m⟩ := Nat.exists_eq_add_of_le a
    rw [m,pow_add,mul_assoc] at e
    exact (t k).2 (Nat.eq_of_mul_eq_mul_left (by positivity) e.symm)
  obtain ⟨k,m⟩ := Nat.exists_eq_add_of_le a
  rw [m,pow_add,mul_assoc] at e
  exact (t k).1 (Nat.eq_of_mul_eq_mul_left (by positivity) e)

theorem propaga (p : 0<x) (q : 0<y) (b : Cita H x y) (v : corte H x y≤s)
    (t : Separados x y) (l : Primero (s+h) (2^s*x) (2^s*y)) (u : corte H x y≤r) :
    Primero (r+h) (2^r*x) (2^r*y) := by
  have e : h≤H := by
    by_contra! g
    exact l.2 (s+H) (by omega) (conserva b s)
  unfold corte at v u
  refine ⟨incluye p q (by unfold corte;omega) l.1,fun j g z=>?_⟩
  rcases le_total j r with f|f
  · exact distintos t f z
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le f
  exact l.2 (s+i) (by omega) (incluye p q (by unfold corte;omega) z)

end CodexBAvocetasCorte
#print axioms CodexBAvocetasCorte.sube
#print axioms CodexBAvocetasCorte.exponente
#print axioms CodexBAvocetasCorte.traslado
#print axioms CodexBAvocetasCorte.incluye
#print axioms CodexBAvocetasCorte.repite
#print axioms CodexBAvocetasCorte.distintos
#print axioms CodexBAvocetasCorte.propaga
