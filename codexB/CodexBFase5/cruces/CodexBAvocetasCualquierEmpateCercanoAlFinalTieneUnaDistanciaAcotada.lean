import CodexBAvocetasLaSumaDeUnFinalDespuesDeCualquierVisita

/- Codex B · R2073 · Avocetas. El mismo examen de la suma para los plazos acota el desplazamiento dividido por la potencia. Si los pesos coinciden la cota vale directamente para la distancia. -/
namespace CodexBAvocetasCualquierEmpateCercanoAlFinalTieneUnaDistanciaAcotada
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia factoriza)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa rango lee avanza visita)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia descompone bit)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (paso cuenta siguiente)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre impar_siguiente par_siguiente)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (cerrado ninguna excluye)
open CodexBAvocetasElExcesoDeImparesYLaDistanciaAntesDelPrimerEncuentro (antes)
open CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia (total)
open CodexBAvocetasUnaSumaExactaEnLugarDeUnaCotaPorBloque (Test crece)
open CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes (uno_exacto dos_exacto)
open CodexBAvocetasLaCuentaQueFaltaDesdeElUltimoCruce (queda)
open CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho (identidad_distancia)
open CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres (ternario)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasLaSumaDeUnFinalDespuesDeCualquierVisita (por_fecha suma_cola)

theorem limite (w : Franja α L n) (h : Paralela L n (n+j))
    (l : i≤L) (o : L-i≤H) (a : Test H J) :
    distancia i n (n+j)<(2*J+1)*potencia i n (n+j) := by
  have t := suma_cola w h l
  rw [factoriza (h.2.2 _ l)] at t
  have z : 4*(distancia i n (n+j):ℚ)+1≤
      (3*total (L-i)+1)*potencia i n (n+j) := by
    apply le_of_mul_le_mul_right _ (positiva i (n+j))
    linarith only [t]
  have g : 3*total (L-i)+1<4*(2*(J:ℚ)+1) := by
    unfold Test at a
    linarith only [a,crece o]
  have p : 0<(potencia i n (n+j):ℚ) := by unfold potencia;positivity
  have m : (distancia i n (n+j):ℚ)<(2*(J:ℚ)+1)*potencia i n (n+j) := by
    linarith only [z,mul_lt_mul_of_pos_right g p]
  exact_mod_cast m

theorem empate (w : Franja α L n) (h : Paralela L n (n+j))
    (l : i≤L) (o : L-i≤H) (a : Test H J) (t : peso i n=peso i (n+j)) :
    distancia i n (n+j)≤2*J := by
  have g := limite w h l o a
  rw [potencia,t,Nat.sub_self,pow_zero,mul_one] at g
  omega

end CodexBAvocetasCualquierEmpateCercanoAlFinalTieneUnaDistanciaAcotada
#print axioms CodexBAvocetasCualquierEmpateCercanoAlFinalTieneUnaDistanciaAcotada.limite
#print axioms CodexBAvocetasCualquierEmpateCercanoAlFinalTieneUnaDistanciaAcotada.empate
