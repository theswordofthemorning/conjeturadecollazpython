import CodexBAvocetasRecortarElIndice

/- Codex B · R759 · Avocetas. Si no aparece una tanda completa de pares entre impares, la longitud total es menor que la suma de los períodos permitidos. -/
namespace CodexBAvocetasApareceUnTramoRecortable
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasPeriodoDeUnDestino (periodo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def limite (W : ℕ) := 3*3^(W+1)-3
def Cabe (j x t P : ℕ) := t+P≤j ∧ peso P (iterar t x)=0

variable {W j x u : ℕ}

theorem positivo (u : ℕ) : 0<periodo u := by unfold periodo;positivity

theorem paso (u : ℕ) : 3*3^u+periodo u=3*3^(u+1) := by unfold periodo;ring

theorem hay (l : u+peso j x≤W) (b : 3*3^(W+1)≤j+3*3^u) :
    ∃ t, Cabe j x t (periodo (u+peso t x)) := by
  induction j using Nat.strong_induction_on generalizing u x with
  | h j ih =>
    have a : 3*3^(u+1)≤3*3^(W+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [←paso] at a
    have r : periodo u≤j := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le r
    rcases Nat.eq_zero_or_pos (peso (periodo u) x) with v|v
    · refine ⟨0,?_⟩
      simp [Cabe,peso,iterar,v]
    have z := positivo u
    let m := u+peso (periodo u) x
    have f : 3*3^(u+1)≤3*3^m :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold m;omega))
    rw [←paso] at f
    rw [Cota.sumaPeso,←add_assoc] at l
    obtain ⟨t,e,c⟩ := ih k (by omega) (u:=m) l (by omega)
    refine ⟨periodo u+t,?_⟩
    unfold Cabe
    rw [Cota.sumaPeso,←add_assoc u,Salidas.sumar,add_assoc (periodo u)]
    exact ⟨Nat.add_le_add_left e _,c⟩

theorem recorta (l : peso j x≤W) (b : limite W≤j) :
    ∃ t, Cabe j x t (periodo (peso t x)) := by
  unfold limite at b
  simpa using hay (u:=0) (W:=W) (x:=x) (j:=j) (by omega) (by omega)

end CodexBAvocetasApareceUnTramoRecortable
#print axioms CodexBAvocetasApareceUnTramoRecortable.positivo
#print axioms CodexBAvocetasApareceUnTramoRecortable.paso
#print axioms CodexBAvocetasApareceUnTramoRecortable.hay
#print axioms CodexBAvocetasApareceUnTramoRecortable.recorta
