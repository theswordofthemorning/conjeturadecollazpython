import CodexBAvocetasUnaReunionRealEnCadaBloqueDeLaGuia

/- Codex B · R1971 · Avocetas. Para cada bloque finito de distancias hay una sola longitud que basta para todos los encuentros ordenados de la franja, simultáneamente para todas las fases. -/
namespace CodexBAvocetasUnTopeComunParaTodasLasPrimerasReunionesOrdenadas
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

def Limite (J K : ℕ) := ∀{α : ℚ} {L z j : ℕ}, Franja α L z → 0<j → j≤J →
  Paralela L z (z+j) → ∃i≤min L K,Paralela i z (z+j)

theorem reduce_franja (h : Franja α L z) (b : K≤L) : Franja α K z :=
  ⟨h.1,h.2.1,fun _ v=>h.2.2 _ (v.trans b)⟩

theorem por_tamano (b : 3*J≤2^B) : Limite J (18*J*(B+1)) := by
  intro α L z j w u t h
  obtain ⟨i,l,v,y,g⟩ := primera w h
  have a := corto v y g u (show 3*j≤2^B by omega)
  have q := Nat.mul_le_mul_right (B+1) (show 18*j≤18*J by omega)
  exact ⟨i,le_min l (a.le.trans q),y⟩

theorem finito (J : ℕ) : ∃K,Limite J K :=
  ⟨_,por_tamano (show 3*J<2^(3*J) from Nat.lt_two_pow_self).le⟩

end CodexBAvocetasUnTopeComunParaTodasLasPrimerasReunionesOrdenadas
#print axioms CodexBAvocetasUnTopeComunParaTodasLasPrimerasReunionesOrdenadas.reduce_franja
#print axioms CodexBAvocetasUnTopeComunParaTodasLasPrimerasReunionesOrdenadas.por_tamano
#print axioms CodexBAvocetasUnTopeComunParaTodasLasPrimerasReunionesOrdenadas.finito
