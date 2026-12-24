import CodexBAvocetasElNumeroDeParesAhorrados

/- Codex B · R1274 · Avocetas. Entre dos pesos con el mismo ahorro prevalece estrictamente el mayor. Basta mirar antes de una pérdida de ahorro o al llegar al final. -/
namespace CodexBAvocetasUnSoloCandidatoPorAhorro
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

theorem sube_precio (f : Firma d i w y) (a : u<v) (b : v≤w)
    (e : ahorro d w y u=ahorro d w y v) : nivel d y u<nivel d y v := by
  have t : 2^(v-u)<3^(v-u) := Nat.pow_lt_pow_left (by decide) (by omega)
  rw [lectura f (a.le.trans b),lectura f b,e]
  conv_lhs => rw [show w-u=(v-u)+(w-v) by omega,add_assoc,pow_add]
  have z := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right t
    (by positivity : 0<2^(w-v+ahorro d w y v))) (by positivity : 0<3^u)
  rwa [←mul_assoc (3^u) (3^_),←pow_add 3,Nat.add_sub_of_le a.le] at z

theorem perdida (f : Firma d i w y) (v : u<w) (h : pico d w y=nivel d y u) :
    ahorro d w y (u+1)<ahorro d w y u := by
  have l : u+1≤w := v
  have t := monotona f (Nat.le_succ u) l
  by_contra! r
  have a := sube_precio f (Nat.lt_succ_self u) l (r.antisymm t)
  exact a.not_ge ((domina l).trans h.le)

theorem iguales (f : Firma d i w y) (h : pico d w y=nivel d y u)
    (l : u≤v) (b : v≤w) (e : ahorro d w y u=ahorro d w y v) : u=v := by
  rcases l.eq_or_lt with a|a
  · exact a
  exact absurd (sube_precio f a b e) (not_lt.mpr ((domina b).trans h.le))

end CodexBAvocetasUnSoloCandidatoPorAhorro
#print axioms CodexBAvocetasUnSoloCandidatoPorAhorro.sube_precio
#print axioms CodexBAvocetasUnSoloCandidatoPorAhorro.perdida
#print axioms CodexBAvocetasUnSoloCandidatoPorAhorro.iguales
