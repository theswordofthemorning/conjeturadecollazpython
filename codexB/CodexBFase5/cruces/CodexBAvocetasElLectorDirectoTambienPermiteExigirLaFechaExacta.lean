import CodexBAvocetasLasDosClasesImparesAlVolverAIgualPeso

/- Codex B · R2075 · Avocetas. La llegada a distancia cero se acepta sólo en el paso previsto. Se sigue descartando una rama cuando pierde el orden y se deja sin certificar una rama viva al agotar la profundidad. -/
namespace CodexBAvocetasElLectorDirectoTambienPermiteExigirLaFechaExacta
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

def fecha (r : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_,q,_ => decide (q=0)
  | b+1,k,p,l,u,q,d =>
    if q=0 then true else if d=0 then decide (k=r) else
    (decide (2*p≤l) ||
      let y := paso 1 q d
      fecha r b (k+1) (2*p) (3*l) (3*min u (2*p)) y.1 y.2) &&
    (decide (u≤2*p) ||
      let y := paso 0 q d
      fecha r b (k+1) (2*p) (max l (2*p)) u y.1 y.2)

theorem destino (w : Franja α L n) (h : Paralela L n (n+j))
    (t : Rota L n (n+j)) (v : i≤L) (z : 0<p) (e : Entre p l u (relativa α i n))
    (f : fecha r b k p l u (potencia i n (n+j)) (distancia i n (n+j))=true) :
    k+(L-i)=r := by
  induction b generalizing p l u i k with
  | zero =>
    have g : potencia i n (n+j)≠0 := by unfold potencia;positivity
    simp [fecha,g] at f
  | succ b ih =>
    have g : potencia i n (n+j)≠0 := by unfold potencia;positivity
    rw [fecha,ite_eq_right g] at f
    rcases v.eq_or_lt with rfl|s
    · rw [ite_eq_left (cerrado h),decide_eq_true_eq] at f
      omega
    rw [ite_eq_right (antes h t s).ne',Bool.and_eq_true] at f
    have a := cuenta h s
    rcases Nat.mod_two_eq_zero_or_one (iterar i n) with m|m
    · obtain ⟨c,y⟩ := par_siguiente w s e m
      rw [m] at a
      have d := f.2
      simp only [a,decide_eq_false (not_le.mpr c),Bool.false_or] at d
      have := ih s (by omega : 0<2*p) y d
      omega
    obtain ⟨c,y⟩ := impar_siguiente z w s e m
    rw [m] at a
    have d := f.1
    simp only [a,decide_eq_false (not_le.mpr c),Bool.false_or] at d
    have := ih s (by omega : 0<2*p) y d
    omega

end CodexBAvocetasElLectorDirectoTambienPermiteExigirLaFechaExacta
#print axioms CodexBAvocetasElLectorDirectoTambienPermiteExigirLaFechaExacta.destino
