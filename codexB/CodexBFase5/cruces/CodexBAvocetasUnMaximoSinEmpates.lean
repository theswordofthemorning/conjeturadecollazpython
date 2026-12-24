import CodexBAvocetasElResponsableTambienEsPregunta

/- Codex B · R1272 · Avocetas. El peso responsable de la comparación es único. Se recupera de la descomposición del máximo en potencias de dos y tres. -/
namespace CodexBAvocetasUnMaximoSinEmpates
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

theorem unidad (n : ℕ) : 2^n%3≠0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod]
    omega

theorem no_iguales (l : u<v) : nivel d y u≠nivel d y v := by
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_lt l
  intro h
  have b : v=u+(a+1) := by omega
  unfold nivel at h
  rw [b,pow_add,mul_assoc] at h
  have z := Nat.eq_of_mul_eq_mul_left (by positivity) h
  rw [pow_succ',mul_assoc] at z
  exact unidad _ (Nat.mod_eq_zero_of_dvd ⟨_,z⟩)

theorem unico (e : pico d w y=nivel d y u) (f : pico d w y=nivel d y v) : u=v := by
  rcases lt_trichotomy u v with l|l|l
  · exact absurd (e.symm.trans f) (no_iguales l)
  · exact l
  exact absurd (f.symm.trans e) (no_iguales l)

theorem exacto (d w y : ℕ) :
    ∃!u, u≤w ∧ pico d w y=nivel d y u := by
  obtain ⟨u,a,h⟩ := alcanza d w y
  exact ⟨u,⟨a,h⟩,fun _ b=>unico b.2 h⟩

end CodexBAvocetasUnMaximoSinEmpates
#print axioms CodexBAvocetasUnMaximoSinEmpates.unidad
#print axioms CodexBAvocetasUnMaximoSinEmpates.no_iguales
#print axioms CodexBAvocetasUnMaximoSinEmpates.unico
#print axioms CodexBAvocetasUnMaximoSinEmpates.exacto
