import CodexBAvocetasLasCondicionesDeFaseAlSepararseSonTresComparacionesEnteras

/- Codex B · R2067 · Avocetas. Cada desplazamiento de desacuerdo admite a lo sumo una reconstrucción. Si es nueve hace falta el largo dos y una fase de por lo menos nueve cuartos. -/
namespace CodexBAvocetasLaSeparacionNueveNecesitariaPasarDeNueveCuartos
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
open CodexBAvocetasLasCondicionesDeFaseAlSepararseSonTresComparacionesEnteras (ancho corta exacta)

theorem prueba_local (h : Sano v) :
    Separa s v ↔ v.q=1 ∧ ∃m u,Clave s m u v.d ∧ ancho s m v := by
  constructor
  · rintro ⟨q,m,u,g,w⟩
    exact ⟨q,m,u,g,(exacta h g).mp w⟩
  rintro ⟨q,m,u,g,w⟩
  exact ⟨q,m,u,g,(exacta h g).mpr w⟩

theorem unica (p : Separa s v) (t : Separa k v₁) (e : v.d=v₁.d) : s=k := by
  obtain ⟨_,_,_,a,_⟩ := p
  obtain ⟨_,_,_,b,_⟩ := t
  rw [e] at a
  exact (fechas a b).1

theorem impar_multiplo (p : Separa s v) : v.d%6=3 := by
  obtain ⟨_,m,u,⟨_,g,_,e,r,t⟩,_⟩ := p
  have a := (obliga r t).2
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  rw [e,pow_succ,mul_comm _ 3,mul_assoc]
  have f : 3^m*u%2=1 := by rw [Nat.mul_mod,impar,g]
  omega

theorem nueve (h : Sano v) (q : v.q=1) (d : v.d=9) :
    Separa s v ↔ s=2 ∧ 9*v.p<4*v.u := by
  have c : Clave 2 2 1 v.d := by rw [d];unfold Clave;decide
  rw [prueba_local h]
  constructor
  · rintro ⟨_,m,u,g,r⟩
    obtain ⟨rfl,rfl,rfl⟩ := fechas c g
    exact ⟨rfl,r.2.1⟩
  rintro ⟨rfl,a⟩
  obtain ⟨_,_,r,t,_⟩ := h
  exact ⟨q,2,1,c,by unfold ancho;norm_num;omega⟩

end CodexBAvocetasLaSeparacionNueveNecesitariaPasarDeNueveCuartos
#print axioms CodexBAvocetasLaSeparacionNueveNecesitariaPasarDeNueveCuartos.prueba_local
#print axioms CodexBAvocetasLaSeparacionNueveNecesitariaPasarDeNueveCuartos.unica
#print axioms CodexBAvocetasLaSeparacionNueveNecesitariaPasarDeNueveCuartos.impar_multiplo
#print axioms CodexBAvocetasLaSeparacionNueveNecesitariaPasarDeNueveCuartos.nueve
