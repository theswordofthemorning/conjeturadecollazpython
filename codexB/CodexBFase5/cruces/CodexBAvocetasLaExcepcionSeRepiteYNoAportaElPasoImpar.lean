import CodexBAvocetasElPrimerRetornoASeisYTodasSusEsperas

/- Codex B · R1967 · Avocetas. Las filas activas a distancia seis con pesos ordenados aparecen desde el largo 33 con esperas de 19 y 27. El socio de la fila inversa carece de la entrada impar necesaria para un adelanto. -/
namespace CodexBAvocetasLaExcepcionSeRepiteYNoAportaElPasoImpar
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

def Fila (M u i : ℕ) := Activa (i+1) ∧ Paralela M (fila M i u) (fila M i u+6)

theorem condicion (h : retorno i) : Activa (i+1) := by
  apply cuando
  unfold retorno Banda at h
  linarith only [h.2]

theorem control (h : Centro M u) (b : i≤M) (t : 33≤M) :
    Fila M u i ↔ retorno i := by
  refine ⟨fun ⟨p,g⟩=>((si_y_solo_si (lado h b p)).mp g).2,fun r=>?_⟩
  exact ⟨condicion r,(si_y_solo_si (lado h b (condicion r))).mpr ⟨t,r⟩⟩

theorem siguiente (h : Centro M u) (a : i+27≤M) (t : 33≤M) (p : Fila M u i) :
    Fila M u (i+cambio i) ∧ ∀s,0<s → s<cambio i → ¬Fila M u (i+s) := by
  obtain ⟨_,v,g,z⟩ := exacta ((control h (by omega : i≤M) t).mp p)
  exact ⟨(control h (by omega) t).mpr g,fun s r q y=>z _ r q
    ((control h (by omega) t).mp y)⟩

theorem sin_entrada (p : z%3=1) (b : x%2=1) : T x≠z+6 := by
  rw [T,ite_eq_right (by omega)]
  omega

end CodexBAvocetasLaExcepcionSeRepiteYNoAportaElPasoImpar
#print axioms CodexBAvocetasLaExcepcionSeRepiteYNoAportaElPasoImpar.condicion
#print axioms CodexBAvocetasLaExcepcionSeRepiteYNoAportaElPasoImpar.control
#print axioms CodexBAvocetasLaExcepcionSeRepiteYNoAportaElPasoImpar.siguiente
#print axioms CodexBAvocetasLaExcepcionSeRepiteYNoAportaElPasoImpar.sin_entrada
