import CodexBAvocetasUnTopeComunParaTodasLasPrimerasReunionesOrdenadas

/- Codex B · R1972 · Avocetas. Dos orígenes de la franja con el mismo resto de K bits y largos al menos K dan las mismas respuestas hasta J, con las primeras fechas exactas. El límite K puede ser cualquier tope válido. -/
namespace CodexBAvocetasUnMismoPrefijoConservaTambienTodosLosFracasos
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
open CodexBAvocetasCopiarYProlongarLaReunionConTodosSusPesos (despues traslada)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (muchas)
open CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos (corto)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta (recurrente)
open CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta (ancla)
open CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble (origen centro)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (Ras)
open CodexBAvocetasUnTopeComunParaTodasLasPrimerasReunionesOrdenadas (Limite reduce_franja por_tamano finito)

def Perfil (J L z M x : ℕ) := ∀j,0<j → j≤J → ∀i,
    (Paralela (min i L) z (z+j) ↔ Paralela (min i M) x (x+j))

theorem minimos (a : Limite J K) (w : Franja α L z) (p : K≤L)
    (t : 0<j) (b : j≤J) (i : ℕ) :
    Paralela (min i L) z (z+j) ↔ Paralela (min i K) z (z+j) := by
  refine ⟨fun v=>?_,fun v=>despues v (by omega)⟩
  obtain ⟨k,l,u⟩ := a (reduce_franja w (min_le_right i L)) t b v
  exact despues u (by omega)

theorem misma_firma (w : Franja α K z) (r : Franja α K x) (J : ℕ) :
    Perfil J K z K x := by
  intro j _ _ i
  have a := reduce_franja w (min_le_right i K)
  have b := reduce_franja r (min_le_right i K)
  exact ⟨fun h=>traslada h le_rfl a b,fun h=>traslada h le_rfl b a⟩

theorem a_igual_resto (w : Franja α K z) (b : z≡x [MOD 2^K]) : Franja α K x := by
  refine ⟨w.1,w.2.1,fun i t=>?_⟩
  have e := decide_pesos.mp b i t
  rw [show inversa i x=inversa i z by rw [inversa,inversa,e]]
  exact w.2.2 i t

theorem copia (a : Limite J K) (w : Franja α L z) (v : Franja β M x)
    (p : K≤L) (q : K≤M) (b : z≡x [MOD 2^K]) : Perfil J L z M x := by
  intro j t u i
  have h := reduce_franja w p
  exact (minimos a w p t u i).trans ((misma_firma h (a_igual_resto h b) J j t u i).trans
    (minimos a v q t u i).symm)

end CodexBAvocetasUnMismoPrefijoConservaTambienTodosLosFracasos
#print axioms CodexBAvocetasUnMismoPrefijoConservaTambienTodosLosFracasos.minimos
#print axioms CodexBAvocetasUnMismoPrefijoConservaTambienTodosLosFracasos.misma_firma
#print axioms CodexBAvocetasUnMismoPrefijoConservaTambienTodosLosFracasos.a_igual_resto
#print axioms CodexBAvocetasUnMismoPrefijoConservaTambienTodosLosFracasos.copia
