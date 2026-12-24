import CodexBAvocetasLaPrimeraAlturaDeCadaResto

/- Codex B · R1267 · Avocetas. El coste de una visita se compara con un solo producto, sin divisiones redondeadas. La altura cero cuesta cero cuando no se exige ningún impar. -/
namespace CodexBAvocetasElPrecioDeCadaPesoMenor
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

theorem cero (y : ℕ) : altura y 0=0 := by
  apply identifica
  simp only [pow_zero,Nat.mod_one]
  obtain ⟨m,v,t⟩ := desde (show Firma 0 0 0 0 from ⟨by decide,by rw [peso],by rw [iterar]⟩)
  rw [show m=0 by omega] at t
  exact t

theorem cota (f : Firma d i w y) (l : u≤w) : u≤altura y u ∧ altura y u+w≤d+u := by
  obtain ⟨m,a,r⟩ := menor f l
  rw [identifica r]
  obtain ⟨j,g⟩ := (r m).mpr le_rfl
  exact ⟨g.cuenta ▸ pocos m j,a⟩

theorem producto (l : k≤d) : Cabe d z u k ↔ z*2^k<3^u*2^d := by
  rw [Cabe,Nat.div_lt_iff_lt_mul (by positivity : 0<3^u),
    ←Nat.mul_lt_mul_right (by positivity : 0<2^k)]
  rw [mul_comm (2^_) (3^u),mul_assoc (3^u),←pow_add,Nat.sub_add_cancel l]

theorem precio (f : Firma d i w y) (l : u≤w) (p : 0<b) :
    Visita d (y+3^w*b) u ↔ (y+3^w*b)*2^altura y u<3^u*2^d := by
  have h := (cota f l).2
  have t : Origen u ((y+3^w*b)%3^u) (altura y u) := by
    rw [(partes l y b).1]
    exact origen f l
  rw [caracteriza (grande l p y) t,producto (by omega)]

end CodexBAvocetasElPrecioDeCadaPesoMenor
#print axioms CodexBAvocetasElPrecioDeCadaPesoMenor.cero
#print axioms CodexBAvocetasElPrecioDeCadaPesoMenor.cota
#print axioms CodexBAvocetasElPrecioDeCadaPesoMenor.producto
#print axioms CodexBAvocetasElPrecioDeCadaPesoMenor.precio
