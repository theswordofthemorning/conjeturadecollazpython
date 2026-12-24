import CodexBAvocetasPesosOchentaYUno

/- Codex B · R690 · Avocetas. En los dos árboles, el número de antecedentes no divisibles por tres está acotado por dos exponenciales de bases 33/25 y 34/25. -/
namespace CodexBAvocetasConteoDeUnidades
open Finset
open CodexBAvocetasDosArboles
open CodexBAvocetasMasa
open CodexBAvocetasPesosOchentaYUno

def unidades (s : Bool) (n y : ℕ) := (arbol s y n).filter fun x=>x%3≠0

theorem pertenece (s : Bool) (n y x : ℕ) :
    x∈unidades s n y ↔ x∈arbol s y n ∧ x%3≠0 := by simp [unidades]

theorem extrae (s : Bool) (f : Peso) (v : ∀ x, x%3=0 → f x=0) (n y : ℕ) :
    masa s f n y=∑ x ∈ unidades s n y,f x := by
  rw [masa,unidades,sum_filter]
  exact Finset.sum_congr rfl fun x _=>by by_cases t : x%3=0 <;> simp [t,v]

theorem dos_lados (s : Bool) (n y : ℕ) :
    33^n*bajo s y≤25^n*((unidades s n y).card*5000) ∧
    25^n*((unidades s n y).card*1413)≤34^n*alto s y := by
  have g (x : ℕ) (t : x%3=0) : bajo s x=0 ∧ alto s x=0 := by
    simpa only [ite_eq_left t] using (repite s x).2.2
  have f (x : ℕ) (t : x∈unidades s n y) : bajo s x≤5000 ∧ 1413≤alto s x := by
    have h := (repite s x).2.2
    have b := ((pertenece ..).mp t).2
    rw [ite_eq_right b] at h
    exact ⟨h.2.1,h.2.2.1⟩
  have l := inferior (s:=s) (f:=bajo s) (a:=33) (b:=25) (fun i=>(repite s i).1) n y
  have u := superior (s:=s) (f:=alto s) (a:=34) (b:=25) (fun i=>(repite s i).2.1) n y
  rw [extrae _ _ (fun x t=>(g x t).1)] at l
  rw [extrae _ _ (fun x t=>(g x t).2)] at u
  constructor
  · apply l.trans
    apply Nat.mul_le_mul_left
    simpa using (Finset.sum_le_sum (s:=unidades s n y) (f:=bajo s) (g:=fun _=>5000)
      (fun i t=>(f i t).1))
  apply le_trans _ u
  apply Nat.mul_le_mul_left
  simpa using (Finset.sum_le_sum (s:=unidades s n y) (f:=fun _=>1413) (g:=alto s)
    (fun i t=>(f i t).2))

theorem cifras : bajo false 2=1784 ∧ alto false 1=4514 ∧ alto true 1=3076 := by
  decide +kernel

end CodexBAvocetasConteoDeUnidades
#print axioms CodexBAvocetasConteoDeUnidades.pertenece
#print axioms CodexBAvocetasConteoDeUnidades.extrae
#print axioms CodexBAvocetasConteoDeUnidades.dos_lados
#print axioms CodexBAvocetasConteoDeUnidades.cifras
