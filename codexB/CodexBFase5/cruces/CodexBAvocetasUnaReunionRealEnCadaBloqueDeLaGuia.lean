import CodexBAvocetasCadaGuiaTieneReunionesRealesADistanciaSeis

/- Codex B · R1970 · Avocetas. Las guías de 42 pasos tienen su primer turno en la visita nueve. En cualquier bloque de 27 visitas con los 33 pasos de margen hay al menos un encuentro, sin entrada impar para la vecina. -/
namespace CodexBAvocetasUnaReunionRealEnCadaBloqueDeLaGuia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (cuando unica)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma extiende)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasUnLectorEnteroQueSoloAfirmaElDescarte (excluye ninguna)
open CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases (Centro fila lado)
open CodexBAvocetasLaFirmaDelSufijo (partes)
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
open CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo (bajo alto turno rango_seis par giro criterio plazo primera)
open CodexBAvocetasCadaGuiaTieneReunionesRealesADistanciaSeis (franja equivalencia aparece siempre)

open CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa (resto)

def Visita (n i : ℕ) :=
    iterar (i+33) n=iterar 33 (iterar i n+6) ∧
    (∀k<33,iterar k (iterar i n)≠iterar k (iterar i n+6)) ∧
    iterar i n%3=1 ∧ ∀x,x%2=1 → T x≠iterar i n+6

theorem cumple (h : Ras (i+33) n) (t : turno i) : Visita n i := by
  obtain ⟨a,b⟩ := siempre h t
  have u : 9≤ i := le_of_not_gt fun l=>primera.2 _ l t
  have p := (fase_mayor i).mpr (le_trans (by norm_num [bajo] : (2:ℚ)/3≤bajo) t.1.le)
  have c : iterar i n%3=1 := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    exact resto (CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos.corta h (by omega)) (by omega) p
  exact ⟨a,b,c,fun _ q=>sin_entrada c q⟩

theorem nueve (h : Ras 42 n) : Visita n 9 := cumple h primera.1

theorem bloque (h : Ras (m+59) n) : ∃i,m≤ i ∧ i<m+27 ∧ turno i ∧ Visita n i := by
  obtain ⟨i,a,b,c⟩ := (plazo 27).mpr le_rfl m
  exact ⟨i,a,b,c,cumple (CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos.corta h (by omega)) c⟩

end CodexBAvocetasUnaReunionRealEnCadaBloqueDeLaGuia
#print axioms CodexBAvocetasUnaReunionRealEnCadaBloqueDeLaGuia.cumple
#print axioms CodexBAvocetasUnaReunionRealEnCadaBloqueDeLaGuia.nueve
#print axioms CodexBAvocetasUnaReunionRealEnCadaBloqueDeLaGuia.bloque
