import CodexBAvocetasElTopeDeRestoDos

/- Codex B · R1465 · Avocetas. Una racha de impares tiene el mayor destino posible. Se calcula la salida exacta y se descartan todos los socios menores durante la racha. -/
namespace CodexBAvocetasLasPrimerasImagenesMaximas
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza misma_clase positiva_x)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo)
open IgualdadIdentitaria (Collatz)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo)
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (minimo visita_min acota)
open CodexBAvocetasElSiguienteDeUnaClase (siguiente)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre agota)
open CodexBAvocetasQuienEstrenaUnVertice (Nuevo prefijo unico inicio)
open CodexBAvocetasElMapaAntesDelCorte (mapa esta dentro crece)
open CodexBAvocetasLosEstrenosCuentanElCrecimiento (activos miembro reduce cantidad)
open CodexBAvocetasCerrarSinPedirSocioMenor (Completo sin_activos completo criterio franja)
open CodexBAvocetasLasDosPruebasConCualquierCierre (copia)
open CodexBAvocetasElUltimoFondoEnElIntervalo (Siempre caracter)
open CodexBAvocetasLaListaFinalDeLosEstrenos (finales finalista queda fija)
open CodexBAvocetasLaPendienteEnteraDeCadaMapa (pendiente inferior afin cero sin_fuga)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElPrimerOrigenAlCorte (Llega menor llega cota propio gana desciende limite)
open CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos (tope cabe baja sucesor tramo acorta)
open CodexBAvocetasBastaElPrimerPasoQueSale (Sale todos pocos)
open CodexBAvocetasLosGanadoresDeLaSalida (mejor retrocede alta origen sigue)
open CodexBAvocetasLosDosPredecesoresDeUnaVisita (retro inversa alcanza)

theorem maximo (n d : ℕ) : 2^d*(iterar d n+1)≤3^d*(n+1) := by
  induction d with
  | zero => simp [iterar]
  | succ d ih =>
    have u : 2*(T (iterar d n)+1)≤3*(iterar d n+1) := by rw [T];split <;> omega
    rw [ultimo,pow_succ,pow_succ',mul_assoc, mul_assoc 3]
    refine (Nat.mul_le_mul_left _ u).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left 3 ih

theorem antes (u : k≤d) : 2^d*(iterar k x+1)≤3^d*(x+1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [pow_add,pow_add,mul_comm (2^k),mul_comm (3^k),mul_assoc,mul_assoc (3^r)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (maximo x k)

theorem salida (e : n+1=2^d*b) : iterar d n+1=3^d*b := by
  induction d generalizing n b with
  | zero => simpa [iterar] using e
  | succ d ih =>
    rw [pow_succ',mul_assoc] at e
    have a : T n+1=2^d*(3*b) := by
      rw [mul_left_comm,T]
      split <;> omega
    rw [iterar,ih a,pow_succ,mul_assoc]

theorem pleno (e : n+1=2^d*b) : Vence d n := by
  intro k u x g
  have v := antes (x:=x) u
  rw [g,salida e,←mul_assoc,mul_comm (2^d),mul_assoc,←e] at v
  have q := Nat.le_of_mul_le_mul_left v (by positivity)
  omega

end CodexBAvocetasLasPrimerasImagenesMaximas
#print axioms CodexBAvocetasLasPrimerasImagenesMaximas.maximo
#print axioms CodexBAvocetasLasPrimerasImagenesMaximas.antes
#print axioms CodexBAvocetasLasPrimerasImagenesMaximas.salida
#print axioms CodexBAvocetasLasPrimerasImagenesMaximas.pleno
