import CodexBAvocetasElMaximoEnLaAlturaDelResto

/- Codex B · R1271 · Avocetas. Todo máximo alcanzado en un peso positivo señala una firma que ya figura en la lista reducida, a su propia altura. -/
namespace CodexBAvocetasElResponsableTambienEsPregunta
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasLaAlturaDeUnSoloRepresentante (Origen desde)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno positiva testigo)
open CodexBAvocetasDosAntecesoresDelPisoInferior (Interior Libera Pendiente Reducida)
open CodexBAvocetasLaBajadaEsUnAntecesor (solo_firma)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLosDosCocientesDeUnaVisita (inversa sube divide)
open CodexBAvocetasTodosLosPesosDelSufijo (recorta menor)
open CodexBAvocetasElPesoDeUnAntecesorInterior (corto tope)
open CodexBAvocetasUnaPruebaParaCadaPeso (Visita Cabe caracteriza)
open CodexBAvocetasLosCocientesDeLasCuatroRamas (partes grande corte abajo)
open CodexBAvocetasSoloHaceFaltaLaUltimaRama (visita pendiente ultima)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura identifica origen inicio recorta_resto crece)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cero cota producto precio)
open Finset (range mem_range)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico domina umbral alcanza extremos debajo)
open CodexBAvocetasTresComparacionesParaUnaPregunta (valor solo_maximo ambas necesario)
open CodexBAvocetasElMaximoEnLaAlturaDelResto (tramo estreno_resto escala actual)

def Record (d w y : ℕ) := Nueva d w y ∧ pico d w y=3^w

theorem entra (p : 0<w) (h : Record d w y) : Pendiente d w y := by
  rw [solo_maximo]
  exact ⟨p,h.1,by rw [h.2];omega⟩

theorem anterior (l : u≤w) : pico d u y≤pico d w y :=
  (umbral ..).mpr fun _ t=>domina (t.trans l)

theorem origen_maximo (f : Firma d i w y) (b : u≤w) (t : pico d w y=nivel d y u) :
    Record (altura y u) u (y%3^u) := by
  refine ⟨estreno_resto f b,actual f b ?_⟩
  exact le_antisymm ((anterior b).trans t.le) (domina le_rfl)

theorem responsable (f : Firma d i w y) :
    ∃u≤w, pico d w y=nivel d y u ∧
      (u=0 ∨ Pendiente (altura y u) u (y%3^u)) := by
  obtain ⟨u,b,t⟩ := alcanza d w y
  refine ⟨u,b,t,?_⟩
  rcases Nat.eq_zero_or_pos u with p|p
  · exact Or.inl p
  exact Or.inr (entra p (origen_maximo f b t))

end CodexBAvocetasElResponsableTambienEsPregunta
#print axioms CodexBAvocetasElResponsableTambienEsPregunta.entra
#print axioms CodexBAvocetasElResponsableTambienEsPregunta.anterior
#print axioms CodexBAvocetasElResponsableTambienEsPregunta.origen_maximo
#print axioms CodexBAvocetasElResponsableTambienEsPregunta.responsable
