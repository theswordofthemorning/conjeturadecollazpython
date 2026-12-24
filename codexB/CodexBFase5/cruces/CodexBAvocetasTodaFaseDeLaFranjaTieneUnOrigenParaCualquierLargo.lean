import CodexBAvocetasLaListaSePuedeRecortarAntesDeBuscarLasEntradas

/- Codex B · R2037 · Avocetas. La fase elegida puede ser cualquier racional del intervalo inicial, también una frontera izquierda del lector inverso. -/
namespace CodexBAvocetasTodaFaseDeLaFranjaTieneUnOrigenParaCualquierLargo
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (intervalo)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto atajo)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa avanza lee visita)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (doble)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion (Estado Responde raiz inicio fin previo regresa)
open CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal (pasa)
open CodexBAvocetasElLectorInversoTambienAcotaLasColasDelEncuentro (un_paso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u w x y z A B C D E F G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ} {v v₀ v₁ v₂ : Estado}

open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial conjunto)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (una)

theorem amplia (w : Franja α L n) (a : b≤1)
    (g : 2*inversa L n≤3^b*α ∧ 3^b*α<3*(2*inversa L n)) :
    Franja α (L+1) (junta L 1 n b) := by
  refine ⟨w.1,w.2.1,fun i t=>?_⟩
  rcases le_or_gt i L with p|p
  · rw [show inversa i (junta L 1 n b)=inversa i n by rw [inversa,inversa,inicial p]]
    exact w.2.2 i p
  rw [show i=L+1 by omega]
  have v : (3:ℚ)^b*inversa (L+1) (junta L 1 n b)=2*inversa L n := by
    rw [inversa,inversa,conjunto,una (by omega),pow_add,pow_succ]
    field_simp
    rw [pow_add,mul_comm]
  have r : 0<(3:ℚ)^b := by positivity
  constructor
  · exact le_of_mul_le_mul_left (v.trans_le g.1) r
  apply lt_of_mul_lt_mul_left _ r.le
  linarith only [v,g.2]

theorem realiza (p : 1≤α) (r : α<3/2) (L : ℕ) : ∃n<2^L,Franja α L n := by
  induction L with
  | zero =>
    refine ⟨0,by decide,p,r,fun i t=>?_⟩
    rw [show i=0 by omega,inversa,peso]
    norm_num
    constructor <;> linarith
  | succ L ih =>
    obtain ⟨n,_,g⟩ := ih
    obtain ⟨l,u⟩ := g.2.2 L le_rfl
    rcases le_or_gt (2*inversa L n) α with h|h
    · exact ⟨_,(arma ..).1,amplia g (show 0≤1 by decide) (by rw [pow_zero];constructor <;> linarith)⟩
    exact ⟨_,(arma ..).1,amplia g (show 1≤1 from le_rfl) (by rw [pow_one];constructor <;> linarith)⟩

end CodexBAvocetasTodaFaseDeLaFranjaTieneUnOrigenParaCualquierLargo
#print axioms CodexBAvocetasTodaFaseDeLaFranjaTieneUnOrigenParaCualquierLargo.amplia
#print axioms CodexBAvocetasTodaFaseDeLaFranjaTieneUnOrigenParaCualquierLargo.realiza
