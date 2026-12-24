import CodexBAvocetasElLectorDirectoTambienPermiteExigirLaFechaExacta

/- Codex B · R2076 · Avocetas. La distancia nueve con fase entre dos y tres sólo cierra por primera vez a 32 pasos y por debajo de nueve cuartos. La once sólo cierra a 37 pasos. -/
namespace CodexBAvocetasLosDosImparesDistinguidosEnUnEmpateInterior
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
open CodexBAvocetasLasDosClasesImparesAlVolverAIgualPeso (par_anterior sin_tres obliga)
open CodexBAvocetasElLectorDirectoTambienPermiteExigirLaFechaExacta (fecha destino)

set_option maxRecDepth 12000

theorem a_nueve : fecha 32 512 0 1 2 3 1 9=true := by decide +kernel
theorem a_once : fecha 37 512 0 1 2 3 1 11=true := by decide +kernel
theorem borde : excluye 512 4 9 12 1 9=true := by decide +kernel

theorem nueve (w : Franja α L n) (h : Paralela L n (n+j))
    (t : Rota L n (n+j)) (l : i<L) (q : potencia i n (n+j)=1)
    (d : distancia i n (n+j)=9) (a : 2≤relativa α i n) :
    L-i=32 ∧ relativa α i n<9/4 := by
  have g := (rango w l.le).2
  have y : Entre 1 2 3 (relativa α i n) := by
    unfold Entre
    norm_num
    exact ⟨a,g⟩
  have z := destino (r:=32) (k:=0) (b:=512) w h t l.le (by decide : 0<1) y (by rw [q,d,a_nueve])
  refine ⟨by omega,?_⟩
  by_contra! p
  have u : Entre 4 9 12 (relativa α i n) := by
    unfold Entre
    norm_num
    constructor <;> linarith only [p,g]
  have e := ninguna w h l.le (by decide : 0<4) u 512
  rw [q,d,borde] at e
  contradiction

theorem once (w : Franja α L n) (h : Paralela L n (n+j))
    (t : Rota L n (n+j)) (l : i<L) (q : potencia i n (n+j)=1)
    (d : distancia i n (n+j)=11) (a : 2≤relativa α i n) :
    L-i=37 := by
  have y : Entre 1 2 3 (relativa α i n) := by
    unfold Entre
    norm_num
    exact ⟨a,(rango w l.le).2⟩
  have z := destino (r:=37) (k:=0) (b:=512) w h t l.le (by decide : 0<1) y (by rw [q,d,a_once])
  omega

end CodexBAvocetasLosDosImparesDistinguidosEnUnEmpateInterior
#print axioms CodexBAvocetasLosDosImparesDistinguidosEnUnEmpateInterior.a_nueve
#print axioms CodexBAvocetasLosDosImparesDistinguidosEnUnEmpateInterior.a_once
#print axioms CodexBAvocetasLosDosImparesDistinguidosEnUnEmpateInterior.borde
#print axioms CodexBAvocetasLosDosImparesDistinguidosEnUnEmpateInterior.nueve
#print axioms CodexBAvocetasLosDosImparesDistinguidosEnUnEmpateInterior.once
