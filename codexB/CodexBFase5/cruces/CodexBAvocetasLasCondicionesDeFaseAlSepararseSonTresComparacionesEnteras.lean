import CodexBAvocetasRecuperarLaReunionEnteraDesdeElPrimerDesacuerdo

/- Codex B · R2066 · Avocetas. El intervalo del lector y el del desacuerdo se recortan sin recorrer fases. Los extremos izquierdos se incluyen y los derechos se excluyen. -/
namespace CodexBAvocetasLasCondicionesDeFaseAlSepararseSonTresComparacionesEnteras
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (intervalo)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos ConAtajo)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto atajo)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa rango lee)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion (Estado Responde raiz inicio fin previo regresa)
open CodexBAvocetasTodaFaseDeLaFranjaTieneUnOrigenParaCualquierLargo (realiza)
open CodexBAvocetasLosExtremosDelIntervaloQueSeLeeAlReves (Sano Paso normal franja)
open CodexBAvocetasUnaRamaAceptadaRespetaLosPesosYLasVisitas (Sigue)
open CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto (Vuelve sano prolonga prueba)
open CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector (desde_fin)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u w x y z A B C D E F G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ} {v v₀ v₁ v₂ : Estado}
open CodexBAvocetasElPrimerBitDistintoSeLeeEnLaDistancia (igual distancia_hasta separa)
open CodexBAvocetasLaFaseYElPesoDeLaPrimeraDivergencia (Cambio fase_zona zona)
open CodexBAvocetasElExponenteTernarioQuedaFijadoPorLaFechaDeDivergencia (obliga coincide)
open CodexBAvocetasLaDistanciaEnLaPrimeraDiscrepanciaIdentificaElComienzo (Clave limpia tritos exponente fechas)
open CodexBAvocetasLaAperturaSePuedeBuscarEnElPrimerDesacuerdo (Separa aparece)
open CodexBAvocetasRecuperarLaReunionEnteraDesdeElPrimerDesacuerdo (reconstruye cubre primer)

def ancho (s m : ℕ) (v : Estado) :=
  2*v.p<v.u ∧ 3^m*v.p<2^s*v.u ∧ 2*2^s*v.l<3*3^m*v.p

theorem corta (g : Cambio s m α β) (b : Entre v.p v.l v.u β) (h : Sano v) :
    ancho s m v := by
  obtain ⟨i,j,k,_,a⟩ := g
  have p : 0<(v.p:ℚ) := by exact_mod_cast h.1
  have x : (2:ℚ)*v.p<v.u := by linarith only [b.2,mul_le_mul_of_nonneg_left k p.le]
  have u : (3:ℚ)^m*v.p<2^s*v.u := by
    have t : (3:ℚ)^m≤2^s*β := by rw [a];exact le_mul_of_one_le_right (by positivity) i
    linarith only [mul_le_mul_of_nonneg_right t p.le,
      mul_lt_mul_of_pos_left b.2 (by positivity : 0<(2:ℚ)^s)]
  have z : (2:ℚ)*2^s*v.l<3*3^m*v.p := by
    have r : (2:ℚ)*2^s*β<3*3^m := by
      linarith only [a,mul_lt_mul_of_pos_left j (by positivity : 0<(3:ℚ)^m)]
    linarith only [mul_lt_mul_of_pos_right r p,
      mul_le_mul_of_nonneg_left b.1 (by positivity : 0≤(2:ℚ)^s)]
  exact ⟨by exact_mod_cast x,by exact_mod_cast u,by exact_mod_cast z⟩

theorem exacta (h : Sano v) (c : Clave s m u D) :
    (∃α β,Cambio s m α β ∧ Entre v.p v.l v.u β) ↔ ancho s m v := by
  constructor
  · rintro ⟨α,β,g,b⟩
    exact corta g b h
  rintro ⟨r,t,z⟩
  let β := max 2 (max ((3:ℚ)^m/2^s) ((v.l:ℚ)/v.p))
  let α := (2:ℚ)^s*β/3^m
  have p : 0<(v.p:ℚ) := by exact_mod_cast h.1
  have d : 0<(2:ℚ)^s := by positivity
  have f : 0<(3:ℚ)^m := by positivity
  have a : 1≤α := by
    rw [show α=(2:ℚ)^s*β/3^m from rfl,one_le_div f,mul_comm]
    exact (div_le_iff₀ d).mp ((le_max_left ..).trans (le_max_right ..))
  have e : 2*2^s*β<3*3^m := by
    rw [mul_comm,←lt_div_iff₀ (by positivity : 0<(2:ℚ)*2^s)]
    apply max_lt
    · rw [lt_div_iff₀ (by positivity)]
      have w : 4*(2:ℚ)^s<3*3^m := by exact_mod_cast c.2.2.2.2.1
      linarith only [w]
    apply max_lt
    · rw [div_lt_div_iff₀ d (by positivity)]
      linarith only [mul_pos f d]
    rw [div_lt_div_iff₀ p (by positivity)]
    have w : (2:ℚ)*2^s*v.l<3*3^m*v.p := by exact_mod_cast z
    linarith only [w]
  have j : β<(v.u:ℚ)/v.p := by
    apply max_lt
    · rw [lt_div_iff₀ p];exact_mod_cast r
    apply max_lt
    · rw [div_lt_div_iff₀ d p,mul_comm (v.u:ℚ)]
      exact_mod_cast t
    exact (div_lt_div_iff_of_pos_right p).mpr (by exact_mod_cast h.2.2.1)
  have b : Entre v.p v.l v.u β := by
    rw [Entre,mul_comm]
    exact ⟨(div_le_iff₀ p).mp ((le_max_right ..).trans (le_max_right ..)),(lt_div_iff₀ p).mp j⟩
  refine ⟨α,β,⟨a,?_,le_max_left ..,(franja h b).2,?_⟩,b⟩
  · rw [show α=(2:ℚ)^s*β/3^m from rfl,div_lt_iff₀ f]
    linarith only [e]
  exact (mul_div_cancel₀ _ f.ne').symm

end CodexBAvocetasLasCondicionesDeFaseAlSepararseSonTresComparacionesEnteras
#print axioms CodexBAvocetasLasCondicionesDeFaseAlSepararseSonTresComparacionesEnteras.corta
#print axioms CodexBAvocetasLasCondicionesDeFaseAlSepararseSonTresComparacionesEnteras.exacta
