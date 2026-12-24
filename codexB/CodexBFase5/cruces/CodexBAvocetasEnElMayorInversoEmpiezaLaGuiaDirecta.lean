import CodexBAvocetasElPrimerRectanguloVacioConCoordenadasCertificadasPorElNucleo

/- Codex B · R1952 · Avocetas. La fase se puede colocar en una visita concreta. Su peso es el entero inferior y la posición siguiente da una hora activa para el retraso del rival. -/
namespace CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen (orden)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (entra)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo perfil Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (preparados retrocede)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta firme)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja)
open CodexBAvocetasDosPasosFijanElRestoDeLaGuia (recorte)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela iguala_pesos)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (cuando)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (representada)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta (prolonga)
open CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes (fuerza)
open CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna (Dos)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}

theorem peso_del_corte (u : 1≤ inversa i n) (v : inversa i n<3/2) :
    peso i n=inferior i := by
  rw [inversa,one_le_div (by positivity)] at u
  have a : 3^peso i n≤2^i := by exact_mod_cast u
  have b : 2^i<3^(peso i n+1) := by
    have r : inversa i n<3 := v.trans (by norm_num)
    rw [inversa,div_lt_iff₀ (by positivity),mul_comm (3:ℚ)] at r
    rw [pow_succ]
    exact_mod_cast r
  have p := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp (a.trans_lt (bajo i).2)
  have q := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp ((bajo i).1.trans_lt b)
  omega

theorem fase_del_corte (u : 1≤ inversa i n) (v : inversa i n<3/2) :
    inversa i n=escala i := by
  rw [inversa,peso_del_corte u v]
  rfl

theorem ancla (h : Franja α L n) :
    ∃i≤L,Activa (i+1) ∧ Franja (escala i) L n := by
  obtain ⟨i,t,v⟩ := representada h
  rw [fase_del_corte v.1 v.2.1] at v
  exact ⟨i,t,cuando v.2.1,v⟩

end CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta
#print axioms CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta.peso_del_corte
#print axioms CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta.fase_del_corte
#print axioms CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta.ancla
