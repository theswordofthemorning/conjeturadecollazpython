import CodexBAvocetasCadaSubconjuntoDeUnBloque

/- Codex B · R961 · Avocetas. Un resto sin ninguna comparación rota permite sustituir cualquier posición de sus tres pisos por su representante par en los dos primeros. -/
namespace CodexBAvocetasLasComparacionesRotas
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad)
open CodexBAvocetasSeisRestosYUnaVuelta (indice lee codigo)
open CodexBAvocetasUnaVueltaEnLosRestosUno (ajenos ajeno impar_D)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z r n D P k w i j e a b M : ℕ} {f : Fila}
def rotas (D : ℕ) (f : Fila) :=
  (Icc 1 (2*D)).filter fun x=>h f x≠h f (x+D)

def limpio (D x : ℕ) (f : Fila) := ∀ y∈rotas D f, ¬x≡y [MOD D]

theorem rota : x∈rotas D f ↔ 0<x ∧ x≤2*D ∧ h f x≠h f (x+D) := by
  rw [rotas,mem_filter,mem_Icc,and_assoc]
  rfl

theorem iguales (u : limpio D x f) (p : 0<x) (a : x≤y) (l : y≤3*D)
    (t : x≡y [MOD D]) : h f x=h f y := by
  have c (z : ℕ) (v : 0<z) (b : z≤2*D) (e : x≡z [MOD D]) : h f z=h f (z+D) :=
    Classical.byContradiction fun g=>u z (rota.mpr ⟨v,b,g⟩) e
  obtain ⟨j,e⟩ := (Nat.modEq_iff_dvd' a).mp t
  have v : j<3 := by
    by_contra! q
    have := Nat.mul_le_mul_left D q
    omega
  interval_cases j
  · rw [mul_zero] at e
    rw [show x=y by omega]
  · rw [mul_one] at e
    rw [c x p (by omega) (Nat.ModEq.refl _),show x+D=y by omega]
  rw [mul_two] at e
  have s : x≡x+D [MOD D] := by unfold Nat.ModEq;rw [Nat.add_mod_right]
  rw [c x p (by omega) (Nat.ModEq.refl _),c _ (by omega) (by omega) s,
    show x+D+D=y by omega]

theorem todos (u : limpio D x f) (p : 0<x) (q : 0<y) (b : x≤3*D)
    (c : y≤3*D) (t : x≡y [MOD D]) : h f x=h f y := by
  rcases le_total x y with v|v
  · exact iguales u p v c t
  exact (iguales (fun z h r=>u z h (t.trans r)) q v b t.symm).symm

theorem par (o : D%2=1) (p : 0<x) (c : x≤3*D) :
    ∃ y, 0<y ∧ y≤D ∧ x≡2*y [MOD D] := by
  obtain ⟨y,v,t,e,_⟩ := CodexBAvocetasUnPeriodoEntreTresPisos.al_par
    (f:=fun _=>false) (fun _ _ _=>rfl) o p c
  exact ⟨y,v,t,e⟩

end CodexBAvocetasLasComparacionesRotas
#print axioms CodexBAvocetasLasComparacionesRotas.rota
#print axioms CodexBAvocetasLasComparacionesRotas.iguales
#print axioms CodexBAvocetasLasComparacionesRotas.todos
#print axioms CodexBAvocetasLasComparacionesRotas.par
