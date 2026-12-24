import CodexBAvocetasLaVentajaDeUnRivalMasRapido

/- Codex B · R1389 · Avocetas. Un rival que gana por pendiente sin reducir el origen obliga a un límite proporcional al peso. -/
namespace CodexBAvocetasElCosteDePerderSinUnSocioMenor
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
open CodexBAvocetasLaVentajaDeUnRivalMasRapido (escala)

theorem cancela (p : 0<A) (a : (q+1)*A≤q*B) (b : B*(3*n)≤A*(3*n+w)) :
    3*n≤q*w := by
  have t := Nat.mul_le_mul_right (3*n) a
  rw [mul_assoc q B] at t
  have g := t.trans (Nat.mul_le_mul_left q b)
  rw [mul_comm (q+1),mul_assoc A,mul_left_comm q A] at g
  have u := Nat.le_of_mul_le_mul_left g p
  rw [add_mul,one_mul,mul_add] at u
  omega

theorem comun (h : Previa d n) (v : n≤x) (e : iterar k x=iterar d n) :
    (2^d*3^peso k x)*(3*n)≤(2^k*3^peso d n)*(3*n+peso d n) := by
  have a := (Nat.mul_le_mul_left (3^peso k x) v).trans
    ((Nat.le_add_right (3^peso k x*x) (extra k x)).trans_eq (identidad k x).symm)
  rw [e] at a
  calc
    _ = 3*(2^d*(3^peso k x*n)) := by ring
    _ ≤ 3*(2^d*(2^k*iterar d n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
    _ = 2^k*(3*(2^d*iterar d n)) := by ring
    _ ≤ _ := by rw [mul_assoc (2^k) (3^peso d n)];exact Nat.mul_le_mul_left _ (origen h)

theorem pequeno (h : Razon d q) (p : Previa d n) (v : n≤x) (l : k≤d)
    (e : iterar k x=iterar d n) (t : 2^k*3^peso d n<2^d*3^peso k x) :
    3*n≤q*peso d n :=
  cancela (by positivity) (escala h l t) (comun p v e)

end CodexBAvocetasElCosteDePerderSinUnSocioMenor
#print axioms CodexBAvocetasElCosteDePerderSinUnSocioMenor.cancela
#print axioms CodexBAvocetasElCosteDePerderSinUnSocioMenor.comun
#print axioms CodexBAvocetasElCosteDePerderSinUnSocioMenor.pequeno
