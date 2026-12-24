import CodexBAvocetasCualquierEmpateCercanoAlFinalTieneUnaDistanciaAcotada

/- Codex B · R2074 · Avocetas. Si la separación en un empate es impar, el siguiente bit de la guía es cero y el anterior uno. El rival ya dio algún paso impar. Quedan sólo dos restos módulo seis. -/
namespace CodexBAvocetasLasDosClasesImparesAlVolverAIgualPeso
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
open CodexBAvocetasCualquierEmpateCercanoAlFinalTieneUnaDistanciaAcotada (limite empate)

theorem par_anterior (w : Franja α L n) (l : i≤L) (g : 2≤relativa α i n) :
    0<peso i n ∧ iterar i n%3=2 := by
  cases i with
  | zero =>
    simp [relativa,inversa,peso] at g
    linarith only [w.2.1,g]
  | succ i =>
    have f := avanza α i n
    have r := (rango w (show i≤L by omega)).2
    rcases Nat.mod_two_eq_zero_or_one (iterar i n) with a|a
    · rw [a,pow_zero] at f
      linarith only [f,r,g]
    rw [partes,a,visita,T,ite_eq_right (by omega)]
    omega

theorem sin_tres (w : Franja α L n) (h : Paralela L n (n+j)) (l : i≤L)
    (t : peso i n=peso i (n+j)) (g : 2≤relativa α i n) :
    distancia i n (n+j)%3≠1 := by
  obtain ⟨p,a⟩ := par_anterior w l g
  have e := descompone h l
  rw [potencia,t,Nat.sub_self,pow_zero,one_mul] at e
  intro u
  have y := (ternario (show iterar i (n+j)%3=0 by omega)).1
  omega

theorem obliga (w : Franja α L n) (h : Paralela L n (n+j)) (l : i<L)
    (t : peso i n=peso i (n+j)) (a : distancia i n (n+j)%2=1) :
    2≤relativa α i n ∧ (distancia i n (n+j)%6=3 ∨ distancia i n (n+j)%6=5) := by
  have f := bit h l.le
  have e := h.2.2 (i+1) l
  rw [partes,partes] at e
  have g := le_of_not_gt (mt (lee w l).mpr (by omega))
  have z := sin_tres w h l.le t g
  exact ⟨g,by omega⟩

end CodexBAvocetasLasDosClasesImparesAlVolverAIgualPeso
#print axioms CodexBAvocetasLasDosClasesImparesAlVolverAIgualPeso.par_anterior
#print axioms CodexBAvocetasLasDosClasesImparesAlVolverAIgualPeso.sin_tres
#print axioms CodexBAvocetasLasDosClasesImparesAlVolverAIgualPeso.obliga
