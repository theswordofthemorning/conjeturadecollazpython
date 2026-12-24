import CodexBAvocetasCuatroPisosParaTodosLosPendientes

/- Codex B · R1295 · Avocetas. Cuenta las salidas de un peso con un límite para el cociente. -/
namespace CodexBAvocetasLasSalidasDeMaximoLimitado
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
open CodexBAvocetasLasSalidasSeInyectanEnLosRecords (salidas aqui compara suficiente)
open CodexBAvocetasTresComparacionesParaUnaPregunta (solo_maximo necesario)
open CodexBAvocetasUnMaximoSinEmpates (unico)
open CodexBAvocetasLevantarSoloLoQuePideElMaximo (antiguo supera ajusta coste)

noncomputable def suaves (d w L : ℕ) : Finset ℕ :=
  (salidas d w).filter fun y=>pico d w y≤2^L*3^w

theorem cubre (p : 0<w) (d L : ℕ) :
    suaves d w L⊆(records (d+2*L)).image (fun z=>z.2%3^w) := by
  intro y a
  obtain ⟨b,v⟩ := mem_filter.mp a
  obtain ⟨i,f⟩ := (aqui ..).mp b
  obtain ⟨m,c,u,z,l,_,g,e⟩ := coste f v
  exact mem_image.mpr ⟨(u,z),(presente ..).mpr ⟨p.trans_le l,m,c,g⟩,e⟩

theorem cantidad (p : 0<w) (d L : ℕ) :
    (suaves d w L).card≤(records (d+2*L)).card :=
  (card_le_card (cubre p d L)).trans card_image_le

end CodexBAvocetasLasSalidasDeMaximoLimitado
#print axioms CodexBAvocetasLasSalidasDeMaximoLimitado.cubre
#print axioms CodexBAvocetasLasSalidasDeMaximoLimitado.cantidad
