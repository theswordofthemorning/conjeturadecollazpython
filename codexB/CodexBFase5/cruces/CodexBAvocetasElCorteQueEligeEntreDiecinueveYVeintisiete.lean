import CodexBAvocetasDosRotacionesEnLaBandaDeSeis

/- Codex B · R1965 · Avocetas. En cada visita a la banda de seis se conoce la fecha exacta de la primera siguiente por un solo corte en 729 sobre 512. -/
namespace CodexBAvocetasElCorteQueEligeEntreDiecinueveYVeintisiete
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

def cambio (i : ℕ) := if escala i<729/512 then 27 else 19

theorem diecinueve (h : retorno i) : retorno (i+19) ↔ 729/512≤escala i := by
  unfold retorno Banda at h ⊢
  have t : 1≤escala i*factor 19 12 := by
    norm_num [factor]
    linarith only [h.1]
  have u : escala i*factor 19 12<3 := by
    norm_num [factor]
    linarith only [h.2]
  rw [mueve t u]
  norm_num [factor]
  exact ⟨fun g=>by linarith only [g.1],fun a=>⟨by linarith only [a],by linarith only [h.2]⟩⟩

theorem veintisiete (h : retorno i) : retorno (i+27) ↔ escala i<729/512 := by
  unfold retorno Banda at h ⊢
  have t : 1≤escala i*factor 27 17 := by
    norm_num [factor]
    linarith only [h.1]
  have u : escala i*factor 27 17<3 := by
    norm_num [factor]
    linarith only [h.2]
  rw [mueve t u]
  norm_num [factor]
  exact ⟨fun g=>by linarith only [g.2],fun a=>⟨by linarith only [h.1],by linarith only [a]⟩⟩

theorem proximo (h : retorno i) : retorno (i+cambio i) := by
  rw [cambio]
  split
  · exact (veintisiete h).mpr (by assumption)
  exact (diecinueve h).mpr (by linarith)

theorem exacta (h : retorno i) :
    0<cambio i ∧ cambio i≤27 ∧ retorno (i+cambio i) ∧
      ∀s,0<s → s<cambio i → ¬retorno (i+s) := by
  have t : cambio i=19 ∨ cambio i=27 := by rw [cambio];split <;> omega
  refine ⟨by omega,by omega,proximo h,fun s p b v=>?_⟩
  rcases distancia h v p (by omega) with rfl|rfl
  · rw [cambio,ite_eq_right (not_lt.mpr ((diecinueve h).mp v))] at b
    omega
  omega

end CodexBAvocetasElCorteQueEligeEntreDiecinueveYVeintisiete
#print axioms CodexBAvocetasElCorteQueEligeEntreDiecinueveYVeintisiete.diecinueve
#print axioms CodexBAvocetasElCorteQueEligeEntreDiecinueveYVeintisiete.veintisiete
#print axioms CodexBAvocetasElCorteQueEligeEntreDiecinueveYVeintisiete.proximo
#print axioms CodexBAvocetasElCorteQueEligeEntreDiecinueveYVeintisiete.exacta
