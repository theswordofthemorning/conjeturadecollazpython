import CodexBAvocetasLasDosRamasBajasDeCadaRecord

/- Codex B · R1378 · Avocetas. Si los prefijos anteriores son firmes, el sumando afín normalizado cuesta a lo sumo un tercio por impar. -/
namespace CodexBAvocetasUnTercioPorCadaPasoImpar
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina producto)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida Menor test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz corta_menor)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence no_baja copia_menor)
open CodexBAvocetasElPrimerIndiceElegido (primero marca menos creciente positivo)
open CodexBAvocetasCuantoTiempoEsperaElPrimerIndice (umbral)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

def Previa (d n : ℕ) := ∀j<d, 2^j≤3^peso j n

theorem previa (h : Elegida d n) : Previa (d+1) n :=
  fun j l=>firme h.1 j (by omega)

theorem tercios (h : Previa d n) : 3*extra d n≤3^peso d n*peso d n := by
  induction d with
  | zero => simp [extra,peso]
  | succ d ih =>
    have b := ih (fun j l=>h j (by omega))
    rw [CodexBAvocetasLaFirmaDelSufijo.partes,extra]
    rcases Nat.mod_two_eq_zero_or_one (iterar d n) with a|a
    · rwa [a,ite_eq_left rfl,add_zero]
    rw [a,ite_eq_right (by decide : (1:ℕ)≠0),pow_succ]
    have t := h d (by omega)
    calc
      _ ≤ 3*(3^peso d n*peso d n+3^peso d n) := by omega
      _ = _ := by ring

theorem origen (h : Previa d n) :
    3*(2^d*iterar d n)≤3^peso d n*(3*n+peso d n) := by
  rw [identidad,mul_add,mul_add (3^peso d n),mul_left_comm 3]
  exact Nat.add_le_add_left (tercios h) _

end CodexBAvocetasUnTercioPorCadaPasoImpar
#print axioms CodexBAvocetasUnTercioPorCadaPasoImpar.previa
#print axioms CodexBAvocetasUnTercioPorCadaPasoImpar.tercios
#print axioms CodexBAvocetasUnTercioPorCadaPasoImpar.origen
