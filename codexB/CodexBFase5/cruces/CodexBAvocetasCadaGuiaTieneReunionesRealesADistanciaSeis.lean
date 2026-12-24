import CodexBAvocetasElMismoEncuentroEnLaDireccionDelTiempo

/- Codex B · R1969 · Avocetas. Si la guía contiene un turno y 33 pasos más, la visita de ese turno se reúne con su vecina seis unidades mayor. La fecha es la primera posible a igual reloj. Basta una guía de 42 pasos para el primer caso. -/
namespace CodexBAvocetasCadaGuiaTieneReunionesRealesADistanciaSeis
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

theorem franja (h : Ras (i+L) n) (u : 2/3<fase i) :
    Franja (1/fase i) L (iterar i n) := by
  have p : 0<fase i := positiva ..
  refine ⟨(one_le_div p).mpr (rango i).2,?_,fun j t=>?_⟩
  · rw [div_lt_div_iff₀ p (by norm_num)];linarith
  have e := CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa.inversas h t
  have b := rango (i+j)
  rw [le_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> linarith only [e,b.1,b.2]

theorem equivalencia (i : ℕ) : Banda (1/fase i) ↔ turno i := by
  have p : 0<fase i := positiva ..
  rw [Banda,turno,Dentro,bajo,alto,le_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

theorem aparece (h : Ras (i+L) n) (u : 2/3<fase i) :
    Paralela L (iterar i n) (iterar i n+6) ↔ 33≤L ∧ turno i := by
  rw [si_y_solo_si (franja h u),equivalencia]

theorem siempre (h : Ras (i+33) n) (t : turno i) :
    iterar (i+33) n=iterar 33 (iterar i n+6) ∧
    ∀k<33,iterar k (iterar i n)≠iterar k (iterar i n+6) := by
  have p : 2/3<fase i := lt_trans (by norm_num [bajo] : (2:ℚ)/3<bajo) t.1
  have w := (aparece h p).mpr ⟨le_rfl,t⟩
  refine ⟨by rw [sumar,w.1],fun k a e=>?_⟩
  have b : iterar 32 (iterar i n)=iterar 32 (iterar i n+6) := by
    rw [show 32=k+(32-k) by omega,sumar,sumar,e]
  have c : peso 32 (iterar i n)=peso 32 (iterar i n+6) := by
    have r := w.2.1
    rw [partes 32,partes 32,b] at r
    omega
  have z := franja h p
  have y := perfil ((equivalencia i).mpr t)
  have r : Franja (1/fase i) 32 (iterar i n) := ⟨z.1,z.2.1,fun _ l=>z.2.2 _ (by omega)⟩
  have q : Franja (1/fase i) 32 origen := ⟨y.1,y.2.1,fun _ l=>y.2.2 _ (by omega)⟩
  exact demora (((misma (j:=6) r q le_rfl).mp ⟨b,c⟩).1)

end CodexBAvocetasCadaGuiaTieneReunionesRealesADistanciaSeis
#print axioms CodexBAvocetasCadaGuiaTieneReunionesRealesADistanciaSeis.franja
#print axioms CodexBAvocetasCadaGuiaTieneReunionesRealesADistanciaSeis.equivalencia
#print axioms CodexBAvocetasCadaGuiaTieneReunionesRealesADistanciaSeis.aparece
#print axioms CodexBAvocetasCadaGuiaTieneReunionesRealesADistanciaSeis.siempre
