import CodexBCuatroCifrasHastaUnaAltura

/- Codex B · R268. En una sola lista finita de posiciones
   se buscan K+1 lecturas distintas de K cifras. Si faltan,
   hay una distancia fija que funciona hasta el final del
   intervalo ensayado. -/
namespace CodexBMorseEnUnTramoFinito
open CodexBOchoFilas (U)
open CodexBCuatroCifrasYElExtremo (Igual)
open CodexBPalabrasDeUnSoloViaje (Amplia Sigue estrecha simetrica acorta)
open CodexBFinDeLosTres (recorta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x K N k i j d : ℕ}
set_option maxHeartbeats 1450000

noncomputable def lista (x N : ℕ) (i : Fin (N+1)) := U^[i.val] x
def Muchas (x K N : ℕ) := Amplia (lista x N) K

theorem par (l : K≤N) (h : ¬Muchas x K N) :
    ∃ i j, i<j ∧ j≤K ∧ Igual (U^[i] x) (U^[j] x) K := by
  by_contra! a
  apply h
  refine ⟨fun i=>⟨i.val,by omega⟩,fun i j g=>?_⟩
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with t|t|t
  · exact False.elim (a _ _ t (by omega) g)
  · exact t
  exact False.elim (a _ _ t (by omega) (simetrica g))

theorem paso (p : Sigue (lista x N) k) (l : i≤N) (r : j≤N)
    (h : Igual (U^[i] x) (U^[j] x) k) : Igual (U^[i] x) (U^[j] x) (k+1) :=
  p ⟨i,by omega⟩ ⟨j,by omega⟩ h

theorem extiende (p : Sigue (lista x N) k) (l : i<j)
    (g : Igual (U^[i] x) (U^[j] x) k) (u : d≤N-j+1) (r : j≤N) :
    Igual (U^[i] x) (U^[j] x) d := by
  have t (a : ℕ) (b : a+j≤N) : Igual (U^[a+i] x) (U^[a+j] x) k := by
    induction a with
    | zero => simpa only [zero_add] using g
    | succ a ih =>
      rw [Nat.succ_add,Nat.succ_add,Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact recorta (paso p (by omega) (by omega) (ih (by omega)))
  intro a b
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply]
  exact paso p (by omega) (by omega) (t a (by omega)) 0 (by omega)

theorem fuerza (l : K≤N) (h : ¬Muchas x K N) :
    ∃ i j, i<j ∧ j≤K ∧ Igual (U^[i] x) (U^[j] x) (N-j+1) := by
  obtain ⟨i,j,r,u,t⟩ := par l h
  obtain ⟨k,b,p⟩ := estrecha (v:=lista x N) h
  exact ⟨i,j,r,u,extiende p r (acorta t b.le) le_rfl (u.trans l)⟩

end CodexBMorseEnUnTramoFinito
#print axioms CodexBMorseEnUnTramoFinito.par
#print axioms CodexBMorseEnUnTramoFinito.paso
#print axioms CodexBMorseEnUnTramoFinito.extiende
#print axioms CodexBMorseEnUnTramoFinito.fuerza

