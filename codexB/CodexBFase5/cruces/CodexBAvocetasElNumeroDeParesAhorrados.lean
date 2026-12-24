import CodexBAvocetasUnMaximoSinEmpates

/- Codex B · R1273 · Avocetas. Al recortar tritos bajos de una firma a su primera altura, la cantidad de pares ahorrados es no creciente y pasa de s a cero. -/
namespace CodexBAvocetasElNumeroDeParesAhorrados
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
open CodexBAvocetasElResponsableTambienEsPregunta (Record entra anterior origen_maximo responsable)
open CodexBAvocetasUnMaximoSinEmpates (no_iguales unico)

noncomputable def ahorro (d w y u : ℕ) := d-w-(altura y u-u)

theorem inicio_ahorro (d w y : ℕ) : ahorro d w y 0=d-w := by rw [ahorro,cero];omega

theorem final_ahorro (r : Nueva d w y) : ahorro d w y w=0 := by
  rw [ahorro,inicio r,Nat.sub_self]

theorem monotona (f : Firma d i w y) (a : u≤v) (b : v≤w) :
    ahorro d w y v≤ahorro d w y u := by
  have t := crece f a b
  unfold ahorro
  omega

theorem formula (f : Firma d i w y) (a : u≤w) :
    d-altura y u=(w-u)+ahorro d w y u := by
  obtain ⟨l,v⟩ := cota f a
  unfold ahorro
  omega

theorem lectura (f : Firma d i w y) (a : u≤w) :
    nivel d y u=3^u*2^((w-u)+ahorro d w y u) := by rw [nivel,formula f a]

end CodexBAvocetasElNumeroDeParesAhorrados
#print axioms CodexBAvocetasElNumeroDeParesAhorrados.inicio_ahorro
#print axioms CodexBAvocetasElNumeroDeParesAhorrados.final_ahorro
#print axioms CodexBAvocetasElNumeroDeParesAhorrados.monotona
#print axioms CodexBAvocetasElNumeroDeParesAhorrados.formula
#print axioms CodexBAvocetasElNumeroDeParesAhorrados.lectura
