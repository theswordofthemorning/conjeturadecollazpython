import CodexBAvocetasElCruceConservaTodasLasDesigualdadesDePeso

/- Codex B · R1993 · Avocetas. Una banda de fases hasta tres abarca tanto la guía directa como su prolongación por la izquierda. Tras una pausa queda siempre una fase de la franja habitual. -/
namespace CodexBAvocetasCualquierPausaInteriorAbreElIntervaloAdecuado
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja escala parte limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela iguala_pesos)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (distancia)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla tramo ultimo valor orden uno avance)
open CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto (separar)
open CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar (cola)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta (propia inversa_final)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (visita)
open CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho (Unica)
open CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso (seis_cota)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase rango)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior perfil bajo Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (retrocede desde)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasLaFirmaDelSufijo (partes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R S : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasUnSufijoDelMismoRivalTieneMasImpares (Cruza alguno minimo_cruce cuenta cruza)
open CodexBAvocetasElCruceConservaTodasLasDesigualdadesDePeso (final_de_cola antes_del_cruce ordenados)

def BandaLarga (β : ℚ) (d n : ℕ) :=
  ∀i≤d,inversa i n≤β ∧ β<3*inversa i n

theorem guia (h : Ras d n) : BandaLarga 1 d n := by
  intro i l
  rw [propia h l]
  exact ⟨(rango i).2,by linarith only [(rango i).1]⟩

theorem doble (h : Ras d n) (u : ∀i≤S,peso i y=perfil S i)
    (v : iterar S y=n) : BandaLarga (escala S) (S+d) y := by
  intro i l
  rcases le_total i S with t|t
  · exact parte u t
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le t
  rw [encadena,inversa_final u,v]
  have w := guia h s (by omega)
  have p : 0<escala S := lt_of_lt_of_le (by norm_num) (limites S).1
  constructor
  · exact mul_le_of_le_one_right p.le w.1
  linarith only [mul_lt_mul_of_pos_left w.2 p]

theorem par (t : iterar s n%2=0) : inversa (s+1) n=2*inversa s n := by
  rw [inversa,inversa,partes,t,add_zero,pow_succ]
  ring

theorem cero_doble (w : BandaLarga β d n) (b : s+2≤d)
    (u : iterar (s+1) n%2=0) : iterar s n%2≠0 := by
  intro t
  have v := (w _ b).1
  rw [par u,par t] at v
  linarith only [v,(w s (by omega)).2,positiva s n]

theorem tras_par (w : BandaLarga β d n) (b : s+1+L=d) (u : iterar s n%2=0) :
    Franja (β/inversa (s+1) n) L (iterar (s+1) n) := by
  have p := positiva (s+1) n
  refine ⟨(one_le_div p).mpr (w _ (by omega)).1,?_,fun i a=>?_⟩
  · rw [div_lt_div_iff₀ p (by norm_num),par u]
    linarith only [(w s (by omega)).2]
  have t := w (s+1+i) (by omega)
  rw [encadena] at t
  rw [le_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> linarith only [t.1,t.2]

end CodexBAvocetasCualquierPausaInteriorAbreElIntervaloAdecuado
#print axioms CodexBAvocetasCualquierPausaInteriorAbreElIntervaloAdecuado.guia
#print axioms CodexBAvocetasCualquierPausaInteriorAbreElIntervaloAdecuado.doble
#print axioms CodexBAvocetasCualquierPausaInteriorAbreElIntervaloAdecuado.par
#print axioms CodexBAvocetasCualquierPausaInteriorAbreElIntervaloAdecuado.cero_doble
#print axioms CodexBAvocetasCualquierPausaInteriorAbreElIntervaloAdecuado.tras_par
