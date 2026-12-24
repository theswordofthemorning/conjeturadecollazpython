import CodexBAvocetasParidad

/- Codex B · R641 · Avocetas. Se pueden cambiar las parejas después de ver cada sufijo. El emparejamiento completo con reuniones reales bastaría. -/
namespace CodexBAvocetasParejas
open Finset
open CodexBAvocetasDiferencias CodexBAvocetasPreguntas CodexBAvocetasParidad
open IgualdadIdentitaria (Identicos Collatz)

-- Se admite cualquier partición en parejas disjuntas.
inductive Empareja (v : ℕ → ℕ) : Finset ℕ → Prop
  | vacia : Empareja v ∅
  | par {p q : ℕ} {S : Finset ℕ} : p≠q → p∉S → q∉S → Identicos (v p) (v q) →
      Empareja v S → Empareja v (insert p (insert q S))

def Admite (S : Finset ℕ) := ∃ v : ℕ → ℕ, Empareja v S

def Cubre (S : Finset ℕ) (a m L : ℕ) := ∀ H, ∃ d≥H, ∀ j, 0<j → j+L<2^d →
  ∃ i≤L, Empareja (numero a m d (j+i)) S

variable {S : Finset ℕ} {a m d i L : ℕ} {v : ℕ → ℕ}

theorem paridad (e : Empareja v S) (x : ℕ) :
    impar S (fun j=>marca x (v j))=false := by
  induction e with
  | vacia => simp [impar]
  | @par p q S ne u t g _ ih =>
    rw [inserta (by simp [ne,u] : p∉insert q S),inserta t,ih,conserva x g,
      Bool.xor_false,Bool.xor_self]

theorem todas (h : Admite S) (g : Collatz) (p : 0<m) (u : 0 < i) (a d : ℕ) :
    Empareja (numero a m d i) S := by
  obtain ⟨v,e⟩ := h
  induction e with
  | vacia => exact .vacia
  | par ne s t _ _ ih =>
    refine .par ne s t (CodexBUnSoloColorQueSeProlongue.todos g ?_ ?_) ih <;>
      unfold numero CodexBTodasLasClasesEnCadaLinea.linea <;> positivity

theorem falla (g : ¬Collatz) (p : 0<m) (h : S.Nonempty) (a L : ℕ) :
    ∃ H, ∀ d≥H, ∃ j, 0<j ∧ j+L<2^d ∧
      ∀ i≤L, ¬Empareja (numero a m d (j+i)) S := by
  obtain ⟨H,e⟩ := ambos g (by decide : 0<1) p h a L true
  refine ⟨H,fun d t=>?_⟩
  obtain ⟨j,w,u,f⟩ := e d t
  refine ⟨j,w,u,fun i b r=>?_⟩
  have k := (paridad r 1).symm.trans (f i b)
  contradiction

theorem basta (p : 0<m) (h : S.Nonempty) (b : Cubre S a m L) : Collatz := by
  by_contra g
  obtain ⟨H,e⟩ := falla g p h a L
  obtain ⟨d,t,r⟩ := b H
  obtain ⟨j,w,u,f⟩ := e d t
  obtain ⟨i,l,z⟩ := r j w u
  exact f i l z

theorem equivalencia (p : 0<m) (h : S.Nonempty) (q : Admite S) (a L : ℕ) :
    Collatz ↔ Cubre S a m L := by
  exact ⟨fun g H=>⟨H,le_rfl,fun j y _=>⟨0,by omega,todas q g p (by omega) a H⟩⟩,basta p h⟩

theorem alguno (p : 0<m) (a : ℕ) :
    Collatz ↔ ∃ S L, Finset.Nonempty S ∧ Cubre S a m L := by
  refine ⟨fun g=>?_,?_⟩
  · have v : Admite {1,2} :=
      ⟨fun _=>1,.par (p:=1) (q:=2) (S:=∅) (by decide) (by simp) (by simp) (IgualdadIdentitaria.identicos_refl _) .vacia⟩
    exact ⟨{1,2},0,by simp,(equivalencia p (by simp) v a 0).mp g⟩
  rintro ⟨_,_,h,b⟩
  exact basta p h b

end CodexBAvocetasParejas
#print axioms CodexBAvocetasParejas.paridad
#print axioms CodexBAvocetasParejas.todas
#print axioms CodexBAvocetasParejas.falla
#print axioms CodexBAvocetasParejas.basta
#print axioms CodexBAvocetasParejas.equivalencia
#print axioms CodexBAvocetasParejas.alguno
