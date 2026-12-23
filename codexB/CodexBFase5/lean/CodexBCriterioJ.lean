import CodexBCorteReal

/- Codex B · M_k es el primer nombre >1 que aún no pertenece
   a una vuelta de J contenida en el corte. -/
namespace CodexBCriterioJ
open CodexBComponente CodexBListaCompleta CodexBUnionReal CodexBImagenReal
open CodexBComponenteAbierta CodexBFila CodexBCima CodexBCorteReal CodexBMinimoCompleto
open CodexBMenorContraejemplo CodexBCaminoReal IgualdadIdentitaria
variable {x b k i m : ℕ}

theorem uno : J 1=0 :=
  (terminal (show Admite 1 by unfold Admite;decide)).mpr (by decide)

theorem fijo (b i : ℕ) : (paso b)^[i+1] 1=0 := by
  induction i with
  | zero => simp [CodexBCorteReal.paso,uno]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    simp [CodexBCorteReal.paso,J]

theorem abierto (a : Libre b x) : ¬Cerrado b x := by
  rintro ⟨i,r⟩
  rw [Function.iterate_succ_apply'] at r
  exact (previo (admite a) a.2.1).mpr ⟨_,r⟩ a

theorem segundo (h : 2≤k) (p : Admite x) (l : 1<x) (w : ¬Cerrado (2^k-1) x) :
    M k≤x := by
  by_cases g : x≤2^k-1
  · obtain ⟨a,u⟩ := datos (by omega : 0<x) g
    obtain ⟨i,e,_⟩ := (CodexBCorteReal.camino p g).mp w
    have q : 1<raiz (2^k-1) x := by
      have := a.1
      by_contra! f
      rw [show raiz (2^k-1) x=1 by omega] at e
      cases i with
      | zero => exact l.ne e
      | succ i => rw [fijo] at e;omega
    exact (CodexBMinimoCompleto.segundo h q a).trans (compara a (by omega) u)
  have := interior h
  omega

theorem exacto (h : 2≤k) :
    IsLeast {x | Admite x ∧ 1<x ∧ ¬Cerrado (2^k-1) x} (M k) :=
  ⟨⟨admite (CodexBMinimoCompleto.libre h),primero h,
    abierto (CodexBMinimoCompleto.libre h)⟩,fun _ q=>segundo h q.1 q.2.1 q.2.2⟩

theorem criterio : Collatz ↔ ∀ x, Admite x → 1<x → VuelveJ x := by
  constructor
  · intro h x p l
    have v : Raices.Minimo 1 := ⟨by decide,fun _ u _=>u⟩
    by_contra w
    obtain ⟨i,e,_⟩ := (CodexBCaminoReal.camino v p
      (identicos_symm ((llega_a_1_iff _).mp (h _ (by omega))))).mp w
    cases i with
    | zero => exact l.ne e
    | succ i =>
      have g (j : ℕ) : J^[j+1] 1=0 := by
        induction j with
        | zero => exact uno
        | succ j ih => rw [Function.iterate_succ_apply',ih];simp [J]
      rw [g] at e;omega
  intro h
  apply CodexBImagenReal.criterio.mpr
  intro x p l
  obtain ⟨i,e⟩ := h x p l
  rw [Function.iterate_succ_apply'] at e
  have q : 0<J (J^[i] x) := by omega
  exact ⟨_,⟨origen q,e⟩,fun z g=>cancela (g.2.symm ▸ (show 0<x by omega)) (g.2.trans e.symm)⟩

end CodexBCriterioJ

#print axioms CodexBCriterioJ.exacto
#print axioms CodexBCriterioJ.criterio

