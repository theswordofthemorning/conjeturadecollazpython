import CodexBAvocetasUnaPruebaParaCadaPeso

/- Codex B · R1264 · Avocetas. A peso menor o igual al de la firma, todas las ramas tienen el mismo resto. El cociente se ordena con la rama. -/
namespace CodexBAvocetasLosCocientesDeLasCuatroRamas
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

theorem partes (a : u≤w) (y p : ℕ) :
    (y+3^w*p)%3^u=y%3^u ∧ (y+3^w*p)/3^u=y/3^u+3^(w-u)*p := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [pow_add,mul_assoc,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by positivity : 0<3^u),Nat.add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

theorem grande (a : u≤w) (v : 0<p) (y : ℕ) : 3^u≤y+3^w*p :=
  (Nat.pow_le_pow_right (by decide) a).trans
    ((Nat.le_mul_of_pos_right _ v).trans (Nat.le_add_left ..))

theorem corte (a : u≤w) (v : 0<p) (h : Origen u (y%3^u) k) :
    Visita d (y+3^w*p) u ↔ y/3^u+3^(w-u)*p<2^(d-k) := by
  have t : Origen u ((y+3^w*p)%3^u) k := by rwa [(partes a y p).1]
  rw [caracteriza (grande a v y) t,Cabe,(partes a y p).2]

theorem abajo (f : Firma d i w y) (a : u≤w) (p : 0<b) (l : b≤c)
    (g : Visita d (y+3^w*c) u) : Visita d (y+3^w*b) u := by
  obtain ⟨k,_,r⟩ := menor f a
  rw [corte a (p.trans_le l) r] at g
  rw [corte a p r]
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _) g

end CodexBAvocetasLosCocientesDeLasCuatroRamas
#print axioms CodexBAvocetasLosCocientesDeLasCuatroRamas.partes
#print axioms CodexBAvocetasLosCocientesDeLasCuatroRamas.grande
#print axioms CodexBAvocetasLosCocientesDeLasCuatroRamas.corte
#print axioms CodexBAvocetasLosCocientesDeLasCuatroRamas.abajo
