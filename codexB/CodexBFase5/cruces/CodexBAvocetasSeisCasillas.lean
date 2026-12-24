import CodexBAvocetasLaFechaDeUnaExcepcion

/- Codex B · R735 · Avocetas. Seis respuestas deciden la existencia a cualquier altura. La máscara es exacta después de un corte explícito, más corto cuando fallan las rachas largas. -/
namespace CodexBAvocetasSeisCasillas
open CodexBAvocetasDelBitAlTramo (Acierto bit)
open CodexBAvocetasUnBloqueDecide (pesoMinimo)
open CodexBAvocetasLaParteBaja (previa vuelve)
open CodexBAvocetasLaFechaDeUnaExcepcion
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def corte (g M p q : ℕ) := if bit g M p q then limite g M else 4*pesoMinimo g M+15
def alguna (g M p q : ℕ) := (List.range 6).any (casilla g M p q)
def Existe (g M p q : ℕ) := ∃ j i, i<2^(j+g) ∧ Acierto g M p q j i

variable {g M p q j : ℕ}

theorem seis (g M p q j : ℕ) : casilla g M p q (j+6)=casilla g M p q j := by
  rw [casilla,casilla,vuelve]

theorem resto (g M p q j t : ℕ) :
    casilla g M p q (j+6*t)=casilla g M p q j := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,←add_assoc,seis,ih]

theorem fecha (l : corte g M p q≤j) : casilla g M p q j=true ↔ Hay g M p q j := by
  unfold corte at l
  split at l
  · exact exacta l
  next t =>
    constructor
    · rw [casilla,Bool.or_eq_true]
      exact fun u=>bajos l (u.resolve_left t)
    rintro ⟨i,_,_,a⟩
    exact activa a

theorem periodicidad (l : corte g M p q≤j) :
    Hay g M p q (j+6) ↔ Hay g M p q j := by
  rw [←fecha (l.trans (Nat.le_add_right ..)),←fecha l,seis]

theorem todas (g M p q : ℕ) :
    alguna g M p q=true ↔ ∃ r<6, ∀ t≥corte g M p q, Hay g M p q (r+6*t) := by
  simp only [alguna,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨r,l,f⟩
    refine ⟨r,l,fun t a=> (fecha (by omega)).mp ?_⟩
    rwa [resto]
  rintro ⟨r,l,f⟩
  refine ⟨r,l,?_⟩
  obtain ⟨i,_,_,b⟩ := f _ le_rfl
  rw [←resto g M p q r (corte g M p q)]
  exact activa b

theorem decide (g M p q : ℕ) : alguna g M p q=true ↔ Existe g M p q := by
  constructor
  · intro t
    obtain ⟨r,_,f⟩ := (todas ..).mp t
    obtain ⟨i,_,a,b⟩ := f _ le_rfl
    exact ⟨_,i,a,b⟩
  rintro ⟨j,i,_,a⟩
  simp only [alguna,List.any_eq_true,List.mem_range]
  refine ⟨j%6,Nat.mod_lt _ (by decide),?_⟩
  rw [←resto g M p q (j%6) (j/6),Nat.mod_add_div]
  exact activa a

end CodexBAvocetasSeisCasillas
#print axioms CodexBAvocetasSeisCasillas.seis
#print axioms CodexBAvocetasSeisCasillas.resto
#print axioms CodexBAvocetasSeisCasillas.fecha
#print axioms CodexBAvocetasSeisCasillas.periodicidad
#print axioms CodexBAvocetasSeisCasillas.todas
#print axioms CodexBAvocetasSeisCasillas.decide
