import CodexBMemoria

/- Codex B. Independientemente de la prueba que se presente al terminar,
   basta que el nodo terminal quede fuera del producto protegido. -/
namespace CodexBEstados
open CodexBMemoria
variable {X Y Q : Type}

structure Maquina (Q : Type) where
  finaliza : Q → Prop
  bit : Q → Bool
  hijoB : Q → Fin 2 → Q
  hijoT : Q → Fin 3 → Q

variable (A : Maquina Q)

/-- Alguna elección de dígitos termina en un número finito de consultas. -/
inductive Termina : Q → Prop where
  | ya {q : Q} : A.finaliza q → Termina q
  | bin {q : Q} (i : Fin 2) : A.bit q=true → Termina (A.hijoB q i) → Termina q
  | ter {q : Q} (i : Fin 3) : A.bit q=false → Termina (A.hijoT q i) → Termina q

variable (M : Marco X Y)

structure Uso (estado : X → Y → Q) : Prop where
  terminal : ∀ x y, M.alcanzado x y → A.finaliza (estado x y) →
    ¬M.bueno x ∨ M.masa y≤0
  puede : ∀ x y, M.alcanzado x y → Termina A (estado x y)
  lectura : ∀ x y, M.alcanzado x y → ¬A.finaliza (estado x y) →
    M.pideBit x y=A.bit (estado x y)
  transB : ∀ x y, M.alcanzado x y → ¬A.finaliza (estado x y) →
    M.pideBit x y=true → ∀ i, estado (M.bit x i) y=A.hijoB (estado x y) i
  transT : ∀ x y, M.alcanzado x y → ¬A.finaliza (estado x y) →
    M.pideBit x y=false → ∀ i, estado x (M.trito y i)=A.hijoT (estado x y) i

theorem ahora {x : X} {y : Y} (h : ¬M.bueno x ∨ M.masa y≤0) (k : ℕ) :
    sale M k x y := by
  cases k with
  | zero => exact h
  | succ n =>
    rw [sale]
    exact h.imp_right Or.inl

theorem aumenta {x : X} {y : Y} {k l : ℕ} (h : sale M k x y) (r : k≤l) :
    sale M l x y := by
  induction k generalizing x y l with
  | zero => exact ahora M h l
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [sale] at h ⊢
      rcases h with h|h|⟨b,i,h⟩|⟨b,i,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨b,i,ih h (by omega)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨b,i,ih h (by omega)⟩))

variable {estado : X → Y → Q}

theorem porEstado (u : Uso A M estado) (q : Q) :
    ∃ n, ∀ x y, M.alcanzado x y → estado x y=q → sale M n x y := by
  by_cases h : Termina A q
  · induction h with
    | ya t =>
      refine ⟨0,?_⟩
      intro x y r e
      exact u.terminal _ _ r (e.symm ▸ t)
    | @bin q i b _ ih =>
      obtain ⟨n,t⟩:=ih
      refine ⟨n+1,?_⟩
      intro x y r e
      by_cases f : A.finaliza (estado x y)
      · exact ahora M (u.terminal _ _ r f) _
      have z : M.pideBit x y=true := by rw [u.lectura _ _ r f,e,b]
      rw [sale]
      refine Or.inr (Or.inr (Or.inl ⟨z,i,t _ _ (M.leeBit _ _ r z _) ?_⟩))
      rw [u.transB _ _ r f z,e]
    | @ter q i b _ ih =>
      obtain ⟨n,t⟩:=ih
      refine ⟨n+1,?_⟩
      intro x y r e
      by_cases f : A.finaliza (estado x y)
      · exact ahora M (u.terminal _ _ r f) _
      have z : M.pideBit x y=false := by rw [u.lectura _ _ r f,e,b]
      rw [sale]
      refine Or.inr (Or.inr (Or.inr ⟨z,i,t _ _ (M.leeTrito _ _ r z _) ?_⟩))
      rw [u.transT _ _ r f z,e]
  exact ⟨0,fun x y r e=>False.elim (h (e ▸ u.puede _ _ r))⟩

theorem porLista (u : Uso A M estado) (l : List Q) :
    ∃ n, ∀ x y, M.alcanzado x y → estado x y∈l → sale M n x y := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons q l ih =>
    obtain ⟨m,a⟩:=porEstado A M u q
    obtain ⟨n,b⟩:=ih
    refine ⟨m+n,?_⟩
    intro x y r h
    rcases List.mem_cons.mp h with c|c
    · exact aumenta M (a _ _ r c) (by omega)
    · exact aumenta M (b _ _ r c) (by omega)

/-- Ninguna máquina finita puede tener una salida desde cada prefijo
    alcanzado si las salidas evitan todos los prefijos protegidos. -/
theorem imposible [Finite Q] {x : X} {y : Y}
    (g : M.bueno x) (m : 0<M.masa y) (r : M.alcanzado x y) :
    ¬Uso A M estado := by
  intro u
  obtain ⟨l,_,h⟩:=Finite.exists_univ_list Q
  obtain ⟨n,t⟩:=porLista A M u l
  exact sinCota M g m r n (fun a b ab=>t _ _ ab (h _))

#print axioms aumenta
#print axioms porEstado
#print axioms imposible
end CodexBEstados
