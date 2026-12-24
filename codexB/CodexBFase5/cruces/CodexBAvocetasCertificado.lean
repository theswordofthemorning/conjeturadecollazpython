import CodexBAvocetasCorte

/- Codex B · R645 · Avocetas. Dos comprobaciones finitas certifican el primer plazo de un emparejamiento y de todas sus copias. -/
namespace CodexBAvocetasCertificado
open Salidas (T iterar)
open CodexBPendientesImpares (Cita)
open CodexBRedDePlazo (evita sin)
open CodexBAvocetasCopias
attribute [local irreducible] Salidas.T Salidas.iterar

def toca (h x y : ℕ) :=
  !(evita h x (iterar h y) && evita h y (iterar h x))

def falta (h x y : ℕ) :=
  !toca h x y && (iterar h x % (2*y) != 0) && (iterar h y % (2*x) != 0)

variable {h x y z k r t : ℕ}

theorem alcanza (h x z : ℕ) (b : evita h x z=false) : Visita h x z := by
  induction h generalizing x with
  | zero =>
    simp only [evita,bne_eq_false_iff_eq] at b
    exact ⟨0,le_rfl,by rw [iterar];exact b⟩
  | succ h ih =>
    rw [evita,Bool.and_eq_false_iff] at b
    rcases b with e|e
    · exact ⟨0,by omega,by rw [iterar];simpa using e⟩
    obtain ⟨i,q,f⟩ := ih (T x) e
    exact ⟨i+1,by omega,by rw [iterar];exact f⟩

theorem lectura (h x y : ℕ) : toca h x y=true ↔ Cita h x y := by
  rw [puntas,toca,Bool.not_eq_true',Bool.and_eq_false_iff]
  constructor
  · exact Or.imp (alcanza _ _ _) (alcanza _ _ _)
  rintro (⟨i,q,e⟩|⟨j,v,e⟩)
  · exact Or.inl (Bool.eq_false_iff.mpr (fun a=>sin a q e))
  exact Or.inr (Bool.eq_false_iff.mpr (fun a=>sin a v e))

theorem descarta (b : z%(2*x)≠0) : ¬Anterior r x z := by
  rintro ⟨k,h,_,rfl⟩
  apply b
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤k from h)
  rw [pow_add,pow_one,mul_right_comm,Nat.mul_mod_right]

theorem sin_cita (a : falta h x y=true) (r : ℕ) :
    ¬Cita (r+h) (2^r*x) (2^r*y) := by
  simp only [falta,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at a
  rw [formula,←lectura,a.1.1]
  exact not_or_intro (by decide) (not_or_intro (descarta a.2) (descarta a.1.2))

-- k = 0, 1, 2 selecciona respectivamente 01|23, 02|13, 03|12.
def izq (k : ℕ) := if k=0 then 2 else 1
def der (k : ℕ) := if k=2 then 2 else 3
abbrev Cuatro := ℕ → ℕ
def copia (r : ℕ) (v : Cuatro) : Cuatro := fun j=>2^r*v j
def Juntas (k h : ℕ) (v : Cuatro) :=
  Cita h (v 0) (v (k+1)) ∧ Cita h (v (izq k)) (v (der k))

def prueba (k h : ℕ) (v : Cuatro) :=
  decide (0<h) && toca h (v 0) (v (k+1)) && toca h (v (izq k)) (v (der k)) &&
    (falta (h-1) (v 0) (v (k+1)) || falta (h-1) (v (izq k)) (v (der k)))

theorem exacta {v : Cuatro} (g : prueba k h v=true) (r t : ℕ) :
    Juntas k t (copia r v) ↔ r+h≤t := by
  simp only [prueba,Bool.and_eq_true,decide_eq_true_eq,lectura,Bool.or_eq_true] at g
  constructor
  · intro p
    by_contra! a
    have b : t≤r+(h-1) := by have := g.1.1.1;omega
    rcases g.2 with e|e
    · exact sin_cita e r (amplia p.1 b)
    exact sin_cita e r (amplia p.2 b)
  exact fun l=>⟨amplia (conserva g.1.1.2 r) l,amplia (conserva g.1.2 r) l⟩

end CodexBAvocetasCertificado
#print axioms CodexBAvocetasCertificado.alcanza
#print axioms CodexBAvocetasCertificado.lectura
#print axioms CodexBAvocetasCertificado.descarta
#print axioms CodexBAvocetasCertificado.sin_cita
#print axioms CodexBAvocetasCertificado.exacta
