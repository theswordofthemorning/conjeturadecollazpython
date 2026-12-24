import CodexBAvocetasElMaximoDeLasAlturasTernarias

/- Codex B · R1269 · Avocetas. Una salida necesita trabajo sólo si supera o iguala el máximo de los niveles. La frontera exacta incluye la igualdad. -/
namespace CodexBAvocetasTresComparacionesParaUnaPregunta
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

theorem valor (r : Nueva d w y) (p : 0<b) :
    Interior d (y+3^w*b) ↔ y+3^w*b<pico d w y := by
  obtain ⟨i,f⟩ := r.1
  rw [visita r p]
  constructor
  · rintro ⟨u,l,v⟩
    exact ((debajo f l.le p).mp v).trans_le (domina l.le)
  intro e
  obtain ⟨u,l,a⟩ := alcanza d w y
  rw [a] at e
  rcases l.eq_or_lt with rfl | l
  · rw [(extremos r).2] at e
    exact absurd (grande le_rfl p y) e.not_ge
  exact ⟨_,l,(debajo f l.le p).mpr e⟩

theorem solo_maximo (d w y : ℕ) :
    Pendiente d w y ↔ 0<w ∧ Nueva d w y ∧ pico d w y≤y+3^w*3 := by
  rw [pendiente]
  refine and_congr_right fun _=>and_congr_right fun r=>?_
  rw [valor r (by decide : 0<3),not_lt]

theorem ambas (r : Nueva d w y) :
    Libera d w y ↔ y+3^w*3<pico d w y := by
  rw [ultima r,valor r (by decide : 0<3)]

theorem necesario (h : Pendiente d w y) (l : u≤w) : nivel d y u<4*3^w := by
  obtain ⟨_,r,a⟩ := (solo_maximo ..).mp h
  obtain ⟨i,f⟩ := r.1
  have b := (domina l).trans a
  have v := limite f
  omega

end CodexBAvocetasTresComparacionesParaUnaPregunta
#print axioms CodexBAvocetasTresComparacionesParaUnaPregunta.valor
#print axioms CodexBAvocetasTresComparacionesParaUnaPregunta.solo_maximo
#print axioms CodexBAvocetasTresComparacionesParaUnaPregunta.ambas
#print axioms CodexBAvocetasTresComparacionesParaUnaPregunta.necesario
