import CodexBAvocetasLevantarSoloLoQuePideElMaximo

/- Codex B · R1294 · Avocetas. Un récord y un desplazamiento entre cero y cuatro recuperan la pregunta. -/
namespace CodexBAvocetasCuatroPisosParaTodosLosPendientes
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

theorem cuatro (h : Pendiente d w y) :
    ∃m≤d+4, ∃u z, w≤u ∧ u≤w+4 ∧ Record m u z ∧ z%3^w=y := by
  obtain ⟨_,r,t⟩ := (solo_maximo ..).mp h
  obtain ⟨i,f⟩ := r.1
  have b := limite f
  exact coste (L:=2) f (by norm_num; omega)

def lee (p : (ℕ × ℕ) × ℕ) : ℕ × ℕ :=
  (p.1.1-p.2,p.1.2%3^(p.1.1-p.2))

theorem recupera (d : ℕ) :
    pendientes d⊆((records (d+4)) ×ˢ range 5).image lee := by
  rintro ⟨w,y⟩ a
  obtain ⟨n,b,h⟩ := (miembro ..).mp a
  obtain ⟨m,c,u,z,l,t,g,e⟩ := cuatro h
  have p := h.1.1
  refine mem_image.mpr ⟨((u,z),u-w),mem_product.mpr
    ⟨(presente ..).mpr ⟨by omega,m,by omega,g⟩,mem_range.mpr (by omega : u-w<5)⟩,?_⟩
  change (u-(u-w),z%3^(u-(u-w)))=(w,y)
  rw [show u-(u-w)=w by omega,e]

theorem cinco (d : ℕ) : (pendientes d).card≤5*(records (d+4)).card := by
  have a := (card_le_card (recupera d)).trans card_image_le
  rwa [card_product,card_range,mul_comm] at a

end CodexBAvocetasCuatroPisosParaTodosLosPendientes
#print axioms CodexBAvocetasCuatroPisosParaTodosLosPendientes.cuatro
#print axioms CodexBAvocetasCuatroPisosParaTodosLosPendientes.recupera
#print axioms CodexBAvocetasCuatroPisosParaTodosLosPendientes.cinco
