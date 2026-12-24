import CodexBAvocetasElCocienteDeUnaDiferencia

/- Codex B · R1388 · Avocetas. La misma cota sirve para cualquier par de multiplicadores con fechas ordenadas. -/
namespace CodexBAvocetasLaVentajaDeUnRivalMasRapido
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
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa previa origen)
open CodexBAvocetasLasCopiasAltasSonLasMenores (precede)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin entera)
open CodexBAvocetasCuandoElRecordBastaParaElIntervalo (necesaria)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo transfiere pareja)
open IgualdadIdentitaria (Identicos LlegaA1 llega_a_1_iff Collatz identicos_refl)
open CodexBAvocetasElCocienteDeUnaDiferencia (Razon mayor alcanza queda prueba baja)

theorem escala (h : Razon d q) (l : k≤d) (a : 2^k*3^w<2^d*3^u) :
    (q+1)*(2^k*3^w)≤q*(2^d*3^u) := by
  rcases le_or_gt u w with t|t
  · have r : 2^k*3^w=(2^k*3^u)*3^(w-u) := by
      rw [mul_assoc,←pow_add,Nat.add_sub_of_le t]
    have b : 2^d*3^u=(2^k*3^u)*2^(d-k) := by
      rw [mul_right_comm,←pow_add,Nat.add_sub_of_le l]
    rw [r,b] at a ⊢
    have g := h.2 (d-k) (by omega) (w-u) (Nat.lt_of_mul_lt_mul_left a)
    rw [mul_left_comm (q+1),mul_left_comm q]
    exact Nat.mul_le_mul_left _ g
  have g : 2*3^w≤3^u := by
    have p := Nat.pow_le_pow_right (by decide : 0<3) t
    rw [pow_succ'] at p
    omega
  have v := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) l) g
  rw [mul_left_comm (2^k)] at v
  have p := h.1
  calc
    _ ≤ (q*2)*(2^k*3^w) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [mul_assoc q];exact Nat.mul_le_mul_left _ v

end CodexBAvocetasLaVentajaDeUnRivalMasRapido
#print axioms CodexBAvocetasLaVentajaDeUnRivalMasRapido.escala
