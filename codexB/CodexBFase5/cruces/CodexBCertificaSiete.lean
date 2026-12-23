import CodexBFilasEnteras

/- Codex B · Control entero de las trayectorias y del momento de
   sus duraciones, sin hipótesis probabilísticas sobre los residuos. -/
namespace CodexBCertificaSiete
open CodexBTrazo
def celda (i : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.1≤18) && decide (Trazo p.1 7 (3*p.2+2) (3*i+2))
def revisa : ℕ → List (ℕ × ℕ) → Bool
  | _,[]=>true
  | i,p::ps=>celda i p && revisa (i+1) ps

def tarifa (p : ℕ × ℕ) : ℕ := 33^p.1*32^(18-p.1)
def pesoTotal : List (ℕ × ℕ) → ℕ
  | []=>0
  | p::ps=>tarifa p + pesoTotal ps
def duracion : List (ℕ × ℕ) → ℕ
  | []=>0
  | p::ps=>p.1 + duracion ps

def Certificado (l : List (ℕ × ℕ)) : Prop :=
  l.length=3^7 ∧ revisa 0 l=true ∧ duracion l=30236 ∧
  15*pesoTotal l ≤ 23*(3^7)*32^18

instance (l : List (ℕ × ℕ)) : Decidable (Certificado l) := by
  unfold Certificado;infer_instance

def entrada (l : List (ℕ × ℕ)) (i : ℕ) := l[i]?.getD (0,0)

theorem valen {l : List (ℕ × ℕ)} {i j : ℕ}
    (h : revisa j l=true) (r : i<l.length) : celda (j+i) (entrada l i)=true := by
  induction l generalizing i j with
  | nil => simp at r
  | cons p ps ih =>
    rw [revisa,Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [show j+i.succ=j+1+i by omega]
      exact ih h.2 (by simpa using r)

theorem valor {l : List (ℕ × ℕ)} {i : ℕ} (h : Certificado l) (r : i<3^7) :
    (entrada l i).1≤18 ∧ Trazo (entrada l i).1 7 (3*(entrada l i).2+2) (3*i+2) := by
  have q := valen h.2.1 (show i<l.length by rwa [h.1])
  simpa only [zero_add,celda,Bool.and_eq_true,decide_eq_true_eq] using q

end CodexBCertificaSiete
#print axioms CodexBCertificaSiete.valor
