import CodexBAvocetasLaExcepcionSeRepiteYNoAportaElPasoImpar

/- Codex B · R1968 · Avocetas. Mirando hacia delante la primera visita es la novena. Las separaciones vuelven a ser 19 y 27. El plazo 27 es óptimo. -/
namespace CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (cuando unica)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma extiende)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (excluye ninguna)
open CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases (Centro fila lado)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos (inicial despues traslada recorta)
open CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres (origen Banda tabla cita demora perfil comun)
open CodexBAvocetasSoloUnaBandaParaLaReunionASeis (izquierda derecha intervalo necesita si_y_solo_si)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (orden)
open CodexBAvocetasDosRotacionesEnLaBandaDeSeis (retorno mueve salto corta distancia)
open CodexBAvocetasElCorteQueEligeEntreDiecinueveYVeintisiete (cambio diecinueve veintisiete proximo exacta)
open CodexBAvocetasElPrimerRetornoASeisYTodasSusEsperas (decide_diez arranca iniciales vuelve hueco techo)
open CodexBAvocetasLaExcepcionSeRepiteYNoAportaElPasoImpar (Fila condicion control siguiente sin_entrada)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase inverso positiva rango)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (Ras)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho)
open CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos (Regreso espera regla)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (fase_mayor)

def bajo := (177147:ℚ)/262144
def alto := (729:ℚ)/1024
def turno (i : ℕ) := Dentro bajo alto i

theorem rango_seis : Intervalo bajo alto := by norm_num [Intervalo,bajo,alto]

theorem par : Ancho bajo alto 27 17 19 12 := by
  refine ⟨by constructor <;> decide,?_,?_,?_⟩ <;> norm_num [bajo,alto,factor,inverso]

def giro (i : ℕ) := espera bajo alto 27 17 19 12 i

theorem criterio (h : turno i) :
    (giro i=19 ∨ giro i=27) ∧ Regreso bajo alto i (giro i) := by
  refine ⟨?_,regla rango_seis par h⟩
  have b := CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza.mayor rango_seis 27 17 19 12 i
  have t : CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza.techo bajo alto 27 17 19 12=27 := by
    norm_num [CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza.techo,bajo,alto,factor,inverso]
  rw [t] at b
  unfold giro espera
  unfold espera at b
  split_ifs at * <;> omega

theorem plazo (B : ℕ) : (∀m,∃i,m≤ i ∧ i<m+B ∧ turno i) ↔ 27≤B := by
  have t := CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque.exacto rango_seis par B
  rw [show CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza.techo bajo alto 27 17 19 12=27 by
    norm_num [CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza.techo,bajo,alto,factor,inverso]] at t
  exact t

theorem primera : turno 9 ∧ ∀i<9,¬turno i := by
  have c (q : ℕ) : turno q ↔ 177147*3^minimo q<262144*2^q ∧
      1024*2^q≤729*3^minimo q := by
    rw [turno,Dentro,bajo,alto,fase,factor,
      div_lt_div_iff₀ (by norm_num) (by positivity),mul_comm _ (262144:ℚ),
      div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (1024:ℚ)]
    norm_cast
  have t : ∀j ∈ range 9,¬(177147*3^minimo j<262144*2^j ∧
      1024*2^j≤729*3^minimo j) := by decide +kernel
  exact ⟨(c 9).mpr (by decide +kernel),fun _ p g=>t _ (mem_range.mpr p) ((c _).mp g)⟩

end CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo
#print axioms CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo.rango_seis
#print axioms CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo.par
#print axioms CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo.criterio
#print axioms CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo.plazo
#print axioms CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo.primera
