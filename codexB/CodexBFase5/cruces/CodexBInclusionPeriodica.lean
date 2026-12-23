import CodexBEmisorObligado

/- Codex B · Dos secuencias periódicas que son traslaciones no
   permiten inclusión estricta ni siquiera a un segundo desfase. -/
namespace CodexBInclusionPeriodica
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBPatronPropio CodexBPeriodoPorPadre
open CodexBCortesPorPadre CodexBRedDeOmar CodexBSeparaLosTrece
open CodexBNudoDeV (En dentro)
open CodexBDesplazaIndice CodexBRecuperaLaEntrada
open CodexBCuatroDescartes CodexBSeisSalidas
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s h d e i j k : ℕ}

theorem vuelta (F : ℕ → Prop) (u : 0<k) (v : ∀ i, F i ↔ F (i+k))
    (g : ∀ i, F (i+h) → F i) (i : ℕ) : F i → F (i+h) := by
  have varios (n t : ℕ) : F (t+n*h) → F t := by
    induction n generalizing t with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,←add_assoc]
      exact fun x=>ih _ (g _ x)
  have periodos (n : ℕ) : F i → F (i+k*n) := by
    induction n with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,←add_assoc];exact fun x=>(v _).mp (ih x)
  intro x
  apply varios (k-1)
  rw [add_assoc,add_comm h,←Nat.succ_mul,show (k-1).succ=k by omega]
  exact periodos h x

def Incluye (r s e : ℕ) := ∀ t, ¬Minima (P s (t+e)) → ¬Minima (P r t)

theorem cierra (p : Padre r) (q : Padre s) (a : Identicos r s d)
    (f : Incluye r s e) : Identicos r s e := by
  obtain ⟨b,l⟩ := inversa q a
  let F := fun i=>¬Minima (P r i)
  have w (t : ℕ) : F (t+(e+b)) → F t := by
    rw [←add_assoc]
    exact fun x=>f _ ((not_congr (l _)).mpr x)
  have i : 0<periodo r := by rw [periodo];positivity
  intro t
  refine not_iff_not.mp ⟨fun x=>?_,f _⟩
  apply (not_congr (l _)).mpr
  rw [add_assoc]
  exact vuelta F i (fun j=>not_congr (suficiente p j)) w t x

def G (r s e : ℕ) := ∀ t,
    iterar 16 (P r t) ≡ iterar 16 (P s (t+e)) [MOD 2^98]

theorem alinea (p : Padre r) (q : Padre s) (l : peso 16 r=11) (v : peso 16 s=11)
    (h : Identicos r s d) (g : ¬especial s)
    (u : ∀ t j, iterar 16 (P r t) ≡ iterar 16 (P s j) [MOD 2^98] →
        Camino (P s j) → Camino (P r t)) :
    ∃ e, G r s e ∧ Identicos r s e := by
  obtain ⟨e,_,a,b⟩ := existe r s
  have f : G r s e := binario (l.trans v.symm) a
  refine ⟨e,f,cierra p q h ?_⟩
  intro t w
  have j := ternario (CodexBFijaLasClaves.clase p q h) b t
  by_cases i : CodexBPrevioDeV.previo (P s (t+e))
  · exact aplica (.inl ((CodexBMismasEntradas.mismas (dentro p _) (dentro q _) j).mpr i))
  have z := CodexBEmisorObligado.camino (dentro q _) v g ⟨i,w⟩
  exact aplica (.inr (.inr (.inl (u _ _ (f _) z))))

end CodexBInclusionPeriodica
#print axioms CodexBInclusionPeriodica.vuelta
#print axioms CodexBInclusionPeriodica.cierra
#print axioms CodexBInclusionPeriodica.alinea
