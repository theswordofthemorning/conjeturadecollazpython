import CodexBAvocetasLasListasQueSeCuentan

/- Codex B · R1289 · Avocetas. El número de récords acumulados domina el de salidas distintas de un peso concreto si se permite el coste de anteponer los impares. -/
namespace CodexBAvocetasLasSalidasSeInyectanEnLosRecords
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso elige sube limite)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil estreno)
open CodexBAvocetasDosAntecesoresDelPisoInferior (Pendiente Reducida)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen inicio crece recorta_resto)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico domina umbral alcanza extremos)
open CodexBAvocetasElMaximoEnLaAlturaDelResto (escala)
open CodexBAvocetasElResponsableTambienEsPregunta (Record entra origen_maximo)
open CodexBAvocetasUnMaximoSinEmpates (unidad no_iguales)
open CodexBAvocetasUnFinalCortoParaElMaximo (potencia)
open CodexBAvocetasDeUnaColumnaBinariaATres (preimagen)
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas nuevas exacta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasAnadirUnTritoSinCambiarLosAnteriores (levanta muchos)
open CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos (techo antes piso minimo)
open CodexBAvocetasTodoRestoAlcanzaUnRecord (extiende barato sin_tope)
open CodexBAvocetasLasListasQueSeCuentan (pendientes records miembro presente cotas conserva)

noncomputable def salidas (d w : ℕ) : Finset ℕ := by
  classical
  exact (range (3^w)).filter fun y=>∃i, Firma d i w y

theorem aqui (d w y : ℕ) : y∈salidas d w ↔ ∃i, Firma d i w y := by
  classical
  rw [salidas,mem_filter]
  refine ⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩
  obtain ⟨_,f⟩ := h
  exact mem_range.mpr (limite f)

theorem incluye (p : 0<w) (a : 2^(d-w+r)≤3^r) :
    salidas d w⊆(records (d+r)).image (fun z=>z.2%3^w) := by
  intro y l
  obtain ⟨i,f⟩ := (aqui ..).mp l
  obtain ⟨m,b,u,z,t,g,e⟩ := extiende f a
  exact mem_image.mpr ⟨(u,z),(presente ..).mpr ⟨p.trans_le t,m,b,g⟩,e⟩

theorem compara (p : 0<w) (a : 2^(d-w+r)≤3^r) :
    (salidas d w).card≤(records (d+r)).card :=
  (card_le_card (incluye p a)).trans card_image_le

theorem suficiente (p : 0<w) (s : ℕ) :
    (salidas (w+s) w).card≤(records (w+3*s)).card := by
  rw [show w+3*s=w+s+2*s by omega]
  apply compara p
  rw [Nat.add_sub_cancel_left,add_comm]
  exact potencia le_rfl

end CodexBAvocetasLasSalidasSeInyectanEnLosRecords
#print axioms CodexBAvocetasLasSalidasSeInyectanEnLosRecords.aqui
#print axioms CodexBAvocetasLasSalidasSeInyectanEnLosRecords.incluye
#print axioms CodexBAvocetasLasSalidasSeInyectanEnLosRecords.compara
#print axioms CodexBAvocetasLasSalidasSeInyectanEnLosRecords.suficiente
