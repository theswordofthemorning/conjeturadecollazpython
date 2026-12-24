import CodexBAvocetasTodoSufijoDeUnSocioMenorPierde

/- Codex B · R1402 · Avocetas. La distancia a la primera potencia de tres por encima del corte controla a todo rival más lento. -/
namespace CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos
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
open CodexBAvocetasElSumandoDeLaColumna (ultimo par impar_ultimo)
open CodexBAvocetasLaPuntuacionDeCadaLlegada (puntos misma_fecha)
open CodexBAvocetasLaZonaDondeVencerExigeSerElegida (uniforme)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasUnIntervaloDeReunionesConUnMenor (borde inicial monotona)
open CodexBAvocetasElSufijoQuePagaElSumando (Paga sufijo)
open CodexBAvocetasTodoSufijoDeUnSocioMenorPierde (pierde comun)

def Superior (d q : ℕ) := ∀m≤d, ∀r, 2^m<3^r → (q+1)*2^m≤q*3^r

def alta (m : ℕ) := 3^(Nat.log 3 (2^m)+1)

theorem sobre (m : ℕ) : 2^m<alta m :=
  Nat.lt_pow_succ_log_self (by decide : 1<3) _

theorem proxima (a : 2^m<3^r) : alta m≤3^r :=
  Nat.pow_le_pow_right (by decide) (Nat.log_lt_of_lt_pow (by positivity) a)

theorem prueba : Superior d q ↔ ∀m≤d, (q+1)*2^m≤q*alta m := by
  refine ⟨fun h m t=>h m t _ (sobre m),?_⟩
  exact fun h m t r a=>(h m t).trans (Nat.mul_le_mul_left _ (proxima a))

theorem escala (h : Superior d q) (l : j≤d) (a : 2^d*3^u<2^j*3^w) :
    (q+1)*(2^d*3^u)≤q*(2^j*3^w) := by
  have t : u≤w := by
    by_contra! b
    exact a.not_ge (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l)
      (Nat.pow_le_pow_right (by decide) b.le))
  have r : 2^j*3^w=(2^j*3^u)*3^(w-u) := by
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le t]
  have b : 2^d*3^u=(2^j*3^u)*2^(d-j) := by
    rw [mul_right_comm,←pow_add,Nat.add_sub_of_le l]
  rw [r,b] at a ⊢
  have g := h (d-j) (by omega) _ (Nat.lt_of_mul_lt_mul_left a)
  rw [mul_left_comm (q+1),mul_left_comm q]
  exact Nat.mul_le_mul_left _ g

end CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos
#print axioms CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos.sobre
#print axioms CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos.proxima
#print axioms CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos.prueba
#print axioms CodexBAvocetasElCocientePorEncimaDeLaPotenciaDeDos.escala
