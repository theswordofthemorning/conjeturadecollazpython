import CodexBAvocetasLaCifraQueDecide

/- Codex B · R750 · Avocetas. Para un destino unidad y un impar, cada vuelta de dieciocho fechas añade un origen, sin excepción en las primeras fechas. -/
namespace CodexBAvocetasUnaMasEnDieciocho
open CodexBAvocetasCuentaDeUnaFibra (cuenta inicial)
open CodexBAvocetasDosSumandos (dos ceros)
open CodexBAvocetasPeriodoDeUnDestino (cambia periodo giro)
open CodexBAvocetasCadaPesoEsUnCuasipolinomio (solo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def unico : ℕ → ℕ → ℕ
  | 0,_ => 0
  | j+1,y => unico j (2*y)+
    if y%3=2 ∧ (2^j*((2*y-1)/3))%9=4 then 1 else 0

theorem directo (j y : ℕ) : cuenta j 1 y=unico j y := by
  induction j generalizing y with
  | zero => simp [inicial,unico]
  | succ j ih =>
    rw [dos,ih,ceros,unico]
    by_cases a : y%3=2 <;> simp [a]

theorem tabla : ∀ y<27, unico 18 y=if y%3=0 then 0 else 1 := by decide +kernel

theorem vuelta (j y : ℕ) :
    cuenta (j+18) 1 y=cuenta j 1 y+if y%3=0 then 0 else 1 := by
  induction j generalizing y with
  | zero =>
    have t : cuenta 18 1 y=cuenta 18 1 (y%27) := by
      have f := cambia 18 1 (y%27) (y/27)
      rw [show 9*3^1=27 by decide,Nat.mod_add_div] at f
      exact f
    rw [zero_add,t,directo,tabla _ (Nat.mod_lt _ (by decide)),
      Nat.mod_mod_of_dvd _ (by decide : 3∣27),inicial]
    simp
  | succ j ih =>
    have e : ∀ z, cuenta (j+18) 0 z=cuenta j 0 z := by
      intro z
      rw [solo]
      exact giro (by decide : 0≤1) j z
    rw [show j+1+18=j+18+1 by omega,dos,dos j,ih,e,zero_add]
    split_ifs <;> omega

theorem vueltas (j k y : ℕ) :
    cuenta (j+18*k) 1 y=cuenta j 1 y+if y%3=0 then 0 else k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←add_assoc,vuelta,ih]
    split <;> omega

end CodexBAvocetasUnaMasEnDieciocho
#print axioms CodexBAvocetasUnaMasEnDieciocho.directo
#print axioms CodexBAvocetasUnaMasEnDieciocho.tabla
#print axioms CodexBAvocetasUnaMasEnDieciocho.vuelta
#print axioms CodexBAvocetasUnaMasEnDieciocho.vueltas
