import CodexBAvocetasDosLetrasQueSePuedenLeer

/- Codex B · R1291 · Avocetas. Un bloque final con un solo impar puede ocupar una o dos fechas. Las dos inyecciones suman sus tamaños en la nueva altura. -/
namespace CodexBAvocetasLasDosImagenesNoSeMezclan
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
open CodexBAvocetasLosDosExtremosDeUnaFirma (non par)
open CodexBAvocetasCincoNivelesDeMargen (eleva)
open CodexBAvocetasDosLetrasQueSePuedenLeer (uno dos letra ambas restos primero segundo)

theorem uno_mas (e : y∈salidas d w) : uno w y∈salidas (d+1) (w+1) := by
  obtain ⟨i,f⟩ := (aqui ..).mp e
  obtain ⟨j,_,g⟩ := sube f (letra w y)
  exact (aqui ..).mpr ⟨_,g⟩

theorem dos_mas (e : y∈salidas d w) : dos w y∈salidas (d+2) (w+1) := by
  obtain ⟨i,f⟩ := (aqui ..).mp (uno_mas e)
  obtain ⟨j,_,g⟩ := sube f (ambas w y)
  exact (aqui ..).mpr ⟨_,g⟩

theorem bajo (e : y∈salidas d w) : y<3^w := by
  obtain ⟨i,f⟩ := (aqui ..).mp e
  exact limite f

theorem separa (d w : ℕ) :
    Disjoint ((salidas (d+1) w).image (uno w)) ((salidas d w).image (dos w)) := by
  rw [disjoint_left]
  intro u a b
  obtain ⟨x,_,e⟩ := mem_image.mp a
  obtain ⟨y,_,g⟩ := mem_image.mp b
  have l := (restos w x).1
  have r := (restos w y).2
  omega

theorem suma (d w : ℕ) : (salidas (d+1) w).card+(salidas d w).card≤
    (salidas (d+2) (w+1)).card := by
  have h : (salidas (d+1) w).image (uno w) ∪ (salidas d w).image (dos w) ⊆
      salidas (d+2) (w+1) := by
    intro x hx
    rcases mem_union.mp hx with l|l
    · obtain ⟨y,r,rfl⟩ := mem_image.mp l
      exact uno_mas r
    obtain ⟨y,r,rfl⟩ := mem_image.mp l
    exact dos_mas r
  have a : Set.InjOn (uno w) ↑(salidas (d+1) w) :=
    fun _ g _ f=>primero (bajo g) (bajo f)
  have b : Set.InjOn (dos w) ↑(salidas d w) :=
    fun _ g _ f=>segundo (bajo g) (bajo f)
  have u := card_le_card h
  rwa [card_union_of_disjoint (separa ..),card_image_of_injOn a,card_image_of_injOn b] at u

end CodexBAvocetasLasDosImagenesNoSeMezclan
#print axioms CodexBAvocetasLasDosImagenesNoSeMezclan.uno_mas
#print axioms CodexBAvocetasLasDosImagenesNoSeMezclan.dos_mas
#print axioms CodexBAvocetasLasDosImagenesNoSeMezclan.bajo
#print axioms CodexBAvocetasLasDosImagenesNoSeMezclan.separa
#print axioms CodexBAvocetasLasDosImagenesNoSeMezclan.suma
