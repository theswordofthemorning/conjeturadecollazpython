import CodexBAvocetasUnaComparacionDePesosEnteros

/- Codex B · R1387 · Avocetas. Una cota finita para el cociente entre una potencia de tres y la diferencia hasta la potencia de dos. -/
namespace CodexBAvocetasElCocienteDeUnaDiferencia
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

def Razon (d q : ℕ) := 1≤q ∧ ∀m≤d, ∀r, 3^r<2^m → (q+1)*3^r≤q*2^m

def mayor (m : ℕ) := 3^Nat.log 3 (2^m-1)

theorem alcanza (g : 3^r<2^m) : 3^r≤mayor m :=
  Nat.pow_le_pow_right (by decide) (Nat.le_log_of_pow_le (by decide : 1<3)
    (by omega : 3^r≤2^m-1))

theorem queda (p : 0<m) : mayor m<2^m := by
  have := Nat.lt_two_pow_self (n:=m)
  exact lt_of_le_of_lt (Nat.pow_log_le_self 3 (by omega : 2^m-1≠0)) (by omega)

theorem prueba (v : 1≤q) :
    Razon d q ↔ ∀m≤d, 0<m → (q+1)*mayor m≤q*2^m := by
  refine ⟨fun h m l p=>h.2 m l _ (queda p),fun h=>⟨v,?_⟩⟩
  intro m l r g
  have p : 0<m := by
    by_contra! a
    rw [show m=0 by omega,pow_zero] at g
    exact g.not_ge (by positivity : 0<3^r)
  exact (Nat.mul_le_mul_left _ (alcanza g)).trans (h m l p)

theorem baja (a : Razon d q) (l : m≤d) : Razon m q :=
  ⟨a.1,fun j t=>a.2 j (t.trans l)⟩

end CodexBAvocetasElCocienteDeUnaDiferencia
#print axioms CodexBAvocetasElCocienteDeUnaDiferencia.alcanza
#print axioms CodexBAvocetasElCocienteDeUnaDiferencia.queda
#print axioms CodexBAvocetasElCocienteDeUnaDiferencia.prueba
#print axioms CodexBAvocetasElCocienteDeUnaDiferencia.baja
