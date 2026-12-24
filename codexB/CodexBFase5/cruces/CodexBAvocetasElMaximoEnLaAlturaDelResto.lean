import CodexBAvocetasTresComparacionesParaUnaPregunta

/- Codex B · R1270 · Avocetas. Todos los niveles anteriores de un resto ternario se transportan a la altura completa multiplicando por la misma potencia de dos. -/
namespace CodexBAvocetasElMaximoEnLaAlturaDelResto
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

theorem tramo (f : Firma d i w y) (a : u≤v) (b : v≤w) :
    nivel d y u=nivel (altura y v) (y%3^v) u * 2^(d-altura y v) := by
  have p := (cota f b).2
  have l := crece f a b
  rw [nivel,nivel,recorta_resto a,mul_assoc,←pow_add,
     show altura y v-altura y u+(d-altura y v)=d-altura y u by omega]

theorem estreno_resto (f : Firma d i w y) (a : u≤w) :
    Nueva (altura y u) u (y%3^u) :=
  (estreno ..).mpr (origen f a)

theorem escala (f : Firma d i w y) (b : v≤w) :
    pico d v y=pico (altura y v) v (y%3^v)*2^(d-altura y v) := by
  apply le_antisymm
  · apply (umbral ..).mpr
    intro u l
    rw [tramo f l b]
    exact Nat.mul_le_mul_right _ (domina l)
  obtain ⟨u,t,r⟩ := alcanza (altura y v) v (y%3^v)
  rw [r,←tramo f t b]
  exact domina t

theorem actual (f : Firma d i w y) (a : u≤w) (l : pico d u y=nivel d y u) :
    pico (altura y u) u (y%3^u)=3^u := by
  rw [escala f a,nivel] at l
  exact Nat.eq_of_mul_eq_mul_right (by positivity) l

end CodexBAvocetasElMaximoEnLaAlturaDelResto
#print axioms CodexBAvocetasElMaximoEnLaAlturaDelResto.tramo
#print axioms CodexBAvocetasElMaximoEnLaAlturaDelResto.estreno_resto
#print axioms CodexBAvocetasElMaximoEnLaAlturaDelResto.escala
#print axioms CodexBAvocetasElMaximoEnLaAlturaDelResto.actual
