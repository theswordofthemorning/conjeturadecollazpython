import CodexBAvocetasUnSoloCandidatoPorAhorro

/- Codex B · R1275 · Avocetas. A una distancia de dos veces el ahorro el peso anterior ya no puede ser el máximo. La ventana se acota por el número de pares de la firma. -/
namespace CodexBAvocetasUnFinalCortoParaElMaximo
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
open CodexBAvocetasElNumeroDeParesAhorrados (ahorro monotona lectura final_ahorro inicio_ahorro)
open CodexBAvocetasUnSoloCandidatoPorAhorro (sube_precio perdida)

theorem potencia (h : 2*s≤r) : 2^(r+s)≤3^r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 2*s+k+s=3*s+k by omega,pow_add,pow_add 3, pow_mul,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

theorem lejos (f : Firma d i w y) (a : u≤w) (l : 2*ahorro d w y u≤w-u) :
    nivel d y u≤3^w := by
  rw [lectura f a]
  have t := Nat.mul_le_mul_left (3^u) (potencia l)
  rwa [←pow_add 3,Nat.add_sub_of_le a] at t

theorem cerca (r : Nueva d w y) (a : u<w) (h : pico d w y=nivel d y u) :
    w-u<2*ahorro d w y u ∧ w-u<2*(d-w) := by
  obtain ⟨i,f⟩ := r.1
  have t : w-u<2*ahorro d w y u := by
    by_contra! l
    have z : pico d w y=nivel d y w := by
      refine le_antisymm ?_ (domina le_rfl)
      rw [h,(extremos r).2]
      exact lejos f a.le l
    exact a.ne (unico h z)
  unfold ahorro at *
  omega

end CodexBAvocetasUnFinalCortoParaElMaximo
#print axioms CodexBAvocetasUnFinalCortoParaElMaximo.potencia
#print axioms CodexBAvocetasUnFinalCortoParaElMaximo.lejos
#print axioms CodexBAvocetasUnFinalCortoParaElMaximo.cerca
