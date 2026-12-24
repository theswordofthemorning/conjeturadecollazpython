import CodexBAvocetasElPesoDeUnAntecesorInterior

/- Codex B · R1263 · Avocetas. En cada peso basta comparar la parte alta ternaria con el espacio de bits disponible por encima de una copia del resto. -/
namespace CodexBAvocetasUnaPruebaParaCadaPeso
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

def Cabe (d z u k : ℕ) := z/3^u<2^(d-k)

def Visita (d z u : ℕ) :=
  ∃x, 0<x ∧ x<2^d ∧ ∃k≤d, peso k x=u ∧ iterar k x=z

theorem espacio (l : k≤d) (x : ℕ) : x/2^k<2^(d-k) ↔ x<2^d := by
  rw [Nat.div_lt_iff_lt_mul (by positivity : 0<2^k),←pow_add,Nat.sub_add_cancel l]

theorem baja (l : k≤d) (u : peso k x=v) (h : iterar k x=z) :
    Cabe d z v k ↔ x<2^d := by
  unfold Cabe
  rw [(inversa u h).2,espacio l]

theorem caracteriza (p : 3^u≤z) (m : Origen u (z%3^u) k) :
    Visita d z u ↔ Cabe d z u k := by
  have a : 1≤z/3^u := (Nat.le_div_iff_mul_le (by positivity : 0<3^u)).mpr (by simpa using p)
  constructor
  · rintro ⟨x,_,b,j,l,u,h⟩
    have q := (m j).mp ⟨_,(inversa u h).1⟩
    exact ((baja l u h).mpr b).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  intro r
  have v : k≤d := by
    by_contra! s
    unfold Cabe at r
    rw [Nat.sub_eq_zero_of_le s.le,pow_zero] at r
    omega
  obtain ⟨i,f⟩ := (m k).mpr le_rfl
  obtain ⟨h,t⟩ := sube f
  exact ⟨_,by positivity,(baja v t h).mp r,k,v,t,h⟩

end CodexBAvocetasUnaPruebaParaCadaPeso
#print axioms CodexBAvocetasUnaPruebaParaCadaPeso.espacio
#print axioms CodexBAvocetasUnaPruebaParaCadaPeso.baja
#print axioms CodexBAvocetasUnaPruebaParaCadaPeso.caracteriza
