import CodexBAvocetasLaReunionASeisEmpiezaEnTreintaYTres

/- Codex B · R1963 · Avocetas. En toda la franja del reloj, la reunión a distancia seis con pesos ordenados se da exactamente en una sola banda de fases y para todo largo a partir de 33. -/
namespace CodexBAvocetasSoloUnaBandaParaLaReunionASeis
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

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

theorem izquierda : excluye 300 729 729 1024 1 6=true := by decide +kernel

theorem derecha : excluye 300 354294 524288 531441 1 6=true := by decide +kernel

theorem intervalo (h : Franja α L n) (b : Paralela L n (n+6)) : Banda α := by
  constructor
  · by_contra! a
    have r : Entre 729 729 1024 (relativa α 0 n) := by
      unfold Entre relativa inversa
      rw [peso]
      norm_num
      constructor <;> linarith only [a,h.1]
    have e := ninguna h b (Nat.zero_le _) (by decide : 0<729) r 300
    simp only [CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.potencia,CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas.distancia,
      peso,iterar,Nat.sub_self,pow_zero,one_mul,Nat.add_sub_cancel_left,izquierda] at e
    contradiction
  by_contra! a
  have r : Entre 354294 524288 531441 (relativa α 0 n) := by
    unfold Entre relativa inversa
    rw [peso]
    norm_num
    constructor <;> linarith only [a,h.2.1]
  have e := ninguna h b (Nat.zero_le _) (by decide : 0<354294) r 300
  simp only [CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.potencia,CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas.distancia,
    peso,iterar,Nat.sub_self,pow_zero,one_mul,Nat.add_sub_cancel_left,derecha] at e
  contradiction

theorem necesita (h : Franja α L n) (b : Paralela L n (n+6)) : 33≤L := by
  by_contra! t
  have w := perfil (intervalo h b)
  have z : Franja α 32 origen := ⟨w.1,w.2.1,fun _ l=>w.2.2 _ (by omega)⟩
  exact demora (recorta b (by omega) h z).1

theorem si_y_solo_si (h : Franja α L n) :
    Paralela L n (n+6) ↔ 33≤L ∧ Banda α :=
  ⟨fun b=>⟨necesita h b,intervalo h b⟩,fun ⟨t,v⟩=>traslada comun t (perfil v) h⟩

end CodexBAvocetasSoloUnaBandaParaLaReunionASeis
#print axioms CodexBAvocetasSoloUnaBandaParaLaReunionASeis.izquierda
#print axioms CodexBAvocetasSoloUnaBandaParaLaReunionASeis.derecha
#print axioms CodexBAvocetasSoloUnaBandaParaLaReunionASeis.intervalo
#print axioms CodexBAvocetasSoloUnaBandaParaLaReunionASeis.necesita
#print axioms CodexBAvocetasSoloUnaBandaParaLaReunionASeis.si_y_solo_si
