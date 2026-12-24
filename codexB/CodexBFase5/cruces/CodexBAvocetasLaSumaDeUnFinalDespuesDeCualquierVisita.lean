import CodexBAvocetasLosOchoEmpatesYNoHayMasHastaSeisDeExceso

/- Codex B · R2072 · Avocetas. La cota local sólo usa la fase normalizada menor que tres. El exceso del rival y el largo recorrido antes del corte quedan libres. -/
namespace CodexBAvocetasLaSumaDeUnFinalDespuesDeCualquierVisita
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

theorem por_fecha (w : Franja α L n) (l : i+k≤L) :
    inversa (i+k) n≤3*fase k*inversa i n := by
  have v := (w.2.2 _ l).1.trans_lt (w.2.2 i (by omega)).2
  rw [encadena,mul_comm (3:ℚ)] at v
  have u := lt_of_mul_lt_mul_left v (positiva ..).le
  rw [inversa,div_lt_iff₀ (by positivity)] at u
  have g : 2^k≤3^(peso k (iterar i n)+1) := by
    rw [pow_succ,mul_comm]
    exact_mod_cast u.le
  have a : minimo k≤peso k (iterar i n)+1 := Nat.clog_le_of_le_pow g
  rw [encadena,mul_comm (inversa i n)]
  apply mul_le_mul_of_nonneg_right _ (positiva ..).le
  rw [inversa,fase,factor,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have z := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) a
  rw [pow_succ] at z
  linarith only [mul_le_mul_of_nonneg_left z (by positivity : 0≤(2:ℚ)^k)]

theorem suma_cola (w : Franja α L n) (h : Paralela L n (n+j)) (l : i≤L) :
    (4*(distancia i n (n+j):ℚ)+1)*inversa i (n+j)-inversa i n≤
    3*total (L-i)*inversa i n := by
  rw [←identidad_distancia h l,queda h l,total,mul_sum,sum_mul]
  apply sum_le_sum
  intro k t
  have z := mem_range.mp t
  exact (sub_le_self _ (positiva ..).le).trans (por_fecha w (by omega))

end CodexBAvocetasLaSumaDeUnFinalDespuesDeCualquierVisita
#print axioms CodexBAvocetasLaSumaDeUnFinalDespuesDeCualquierVisita.por_fecha
#print axioms CodexBAvocetasLaSumaDeUnFinalDespuesDeCualquierVisita.suma_cola
