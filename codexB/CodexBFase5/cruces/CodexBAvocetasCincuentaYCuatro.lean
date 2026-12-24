import CodexBAvocetasTresFirmasEnUnaFecha

/- Codex B · R794 · Avocetas. El conteo de las tres familias tiene segunda diferencia exactamente 54 al espaciar los niveles de 54 en 54, desde la profundidad dos. -/
namespace CodexBAvocetasCincuentaYCuatro
open CodexBAvocetasCuentaDeUnaFibra (cuenta)
open CodexBAvocetasTresFirmasEnUnaFecha (tres cuantos)
open CodexBAvocetasPeriodoDeUnDestino (periodo giro)
open CodexBAvocetasCadaPesoEsUnCuasipolinomio (solo)
open CodexBAvocetasLaDiferenciaSuperior (exacta)
open CodexBAvocetasDiferenciasDeUnConteo (dif delta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def prediccion (j : ℕ) := (tres j).card

theorem par (j y : ℕ) : cuenta (j+54) 0 y=cuenta j 0 y := by
  rw [solo]
  exact giro (by decide : 0≤2) j y

theorem doble (j : ℕ) :
    cuenta (j+108) 2 152+cuenta j 2 152=2*cuenta (j+54) 2 152+54 := by
  have h := exacta 1 j 152 (by decide)
  rw [show periodo (1+1)=54 by decide,show 1+1=2 by decide] at h
  simp only [dif,delta,add_assoc,pow_one,Nat.cast_ofNat,Nat.reduceAdd] at h
  omega

theorem exacto (j : ℕ) : prediccion (j+108)+prediccion j=2*prediccion (j+54)+54 := by
  simp only [prediccion,cuantos,show j+108=j+54+54 by omega,par]
  have h := doble j
  rw [show j+108=j+54+54 by omega] at h
  omega

end CodexBAvocetasCincuentaYCuatro
#print axioms CodexBAvocetasCincuentaYCuatro.par
#print axioms CodexBAvocetasCincuentaYCuatro.doble
#print axioms CodexBAvocetasCincuentaYCuatro.exacto
