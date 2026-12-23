import CodexBAislados

/- Codex B · Dos criterios en términos de una sola clase elegida.
   En cada uno se exige una relación sobre V sólo donde sus dos
   vecinos más pequeños concuerdan respecto de esa clase. -/
namespace CodexBImparEntreDos
open Filter CodexBBalanceDoble CodexBAislados CodexBPuentesV CodexBClaseComun
open CodexBFronteraClase CodexBVRepetidas IgualdadIdentitaria
variable {m y n x : ℕ} {P Q : ℕ → Prop}

def DosSi (m n : ℕ) :=
  0<n ∧ Identicos n m ∧ Identicos (n+1) m ∧ ¬Identicos (V n) m
def DosNo (m n : ℕ) :=
  0<n ∧ ¬Identicos n m ∧ ¬Identicos (n+1) m ∧ Identicos (V n) m

theorem quita (b : ℕ) (h : Raro P) (s : ∀ n≥b, Q n → P n) : Raro Q := by
  have r : Raro (fun n=>b≤n ∧ Q n) := h.menor (fun n g=>s n g.1 g.2)
  unfold Raro at *
  apply r.congr_atTop
  filter_upwards [eventually_ge_atTop b] with n e
  classical
  unfold coste
  by_cases a : Q n
  · exact (ite_eq_left (And.intro (show b≤n from e) a)).trans (ite_eq_left a).symm
  · simp [a]

theorem alta : marca m x=1 ↔ Identicos x m := by
  unfold marca Clase
  split <;> simp_all

theorem baja : marca m x=0 ↔ ¬Identicos x m := by
  unfold marca Clase
  split <;> simp_all

theorem vertice (m n : ℕ) : marca m (2*n+1)=marca m (V n) := by
  apply misma
  refine ⟨1,0,?_⟩
  change paso (2*n+1)=V n
  rw [paso_impar (by omega)]
  unfold V;omega

theorem vecino (l : 0<n) : Fuera (marca m) n ↔ DosSi m n := by
  rw [Fuera,vertice,alta,baja,alta,DosSi]
  tauto

theorem centro (l : 0<n) : Dentro (marca m) n ↔ DosNo m n := by
  rw [Dentro,vertice,baja,alta,baja,DosNo]
  tauto

theorem dos (p : 0<m) (l : 0<y) (h : ¬Identicos m y) :
    ¬Raro (DosSi m) ∧ ¬Raro (DosNo m) := by
  obtain ⟨a,b⟩ := ambos p l h
  exact ⟨fun u=>a (quita 1 u (fun _ t=>(vecino t).mp)),
    fun u=>b (quita 1 u (fun _ t=>(centro t).mp))⟩

theorem deriva (p : 0<m) (h : Raro (DosSi m) ∨ Raro (DosNo m)) : Collatz := by
  have v (x : ℕ) (t : 0<x) : Identicos m x := by
    by_contra y
    exact h.elim (dos p t y).1 (dos p t y).2
  intro x l
  exact (llega_a_1_iff _).mpr (identicos_trans (identicos_symm (v x l)) (v 1 (by decide)))

theorem juntas (c : Collatz) (p : 0<m) :
    Raro (DosSi m) ∧ Raro (DosNo m) := by
  have v (x : ℕ) (t : 0<x) : Identicos x m :=
    identicos_trans ((llega_a_1_iff _).mp (c x t))
      (identicos_symm ((llega_a_1_iff _).mp (c m p)))
  have h : Raro (fun _=>False) := by unfold Raro coste;simp
  exact ⟨h.menor (fun n e=>e.2.2.2 (v (V n) (by unfold V;omega))),
    h.menor (fun n e=>e.2.1 (v n e.1))⟩

theorem dos_si (p : 0<m) : Raro (DosSi m) ↔ Collatz :=
  ⟨fun t=>deriva p (Or.inl t),fun h=>(juntas h p).1⟩

theorem dos_no (p : 0<m) : Raro (DosNo m) ↔ Collatz :=
  ⟨fun t=>deriva p (Or.inr t),fun h=>(juntas h p).2⟩

theorem mayores (t : ¬Raro P) (h : Raro Q) (b : ℕ) :
    ∃ n≥b, P n ∧ ¬Q n := by
  by_contra! f
  exact t (quita b h f)

theorem con_excepciones (p : 0<m) (l : 0<y) (h : ¬Identicos m y)
    (g : Raro Q) (b : ℕ) :
    (∃ n≥b, DosSi m n ∧ ¬ Q n) ∧ (∃ n≥b, DosNo m n ∧ ¬ Q n) :=
  ⟨mayores (dos p l h).1 g b,mayores (dos p l h).2 g b⟩

end CodexBImparEntreDos
#print axioms CodexBImparEntreDos.dos
#print axioms CodexBImparEntreDos.dos_si
#print axioms CodexBImparEntreDos.dos_no
#print axioms CodexBImparEntreDos.con_excepciones
