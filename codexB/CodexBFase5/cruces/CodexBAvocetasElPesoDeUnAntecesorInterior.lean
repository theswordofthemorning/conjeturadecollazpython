import CodexBAvocetasTodosLosPesosDelSufijo

/- Codex B · R1262 · Avocetas. Una llegada a la salida de una firma nueva en d pasos o menos no aumenta el peso. Si el origen está por debajo de 2^d y se usó una rama positiva, se pierden peso y tiempo. -/
namespace CodexBAvocetasElPesoDeUnAntecesorInterior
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

theorem tope (r : Nueva d w y) (l : k≤d) (g : iterar k x=y+3^w*p)
    (u : w≤peso k x) : k=d ∧ peso k x=w := by
  obtain ⟨i,f⟩ := r.1
  obtain ⟨j,n,b,a⟩ := recorta u g
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (limite f)] at a
  have e := ((estreno ..).mp r j).mp ⟨_,a⟩
  omega

theorem corto (r : Nueva d w y) (l : k≤d) (g : iterar k x=y+3^w*p)
    (b : x<2^d) (a : 0<p) : peso k x<w ∧ k<d := by
  have z : 3^w≤ iterar k x := by
    rw [g]
    exact (Nat.le_mul_of_pos_right _ a).trans (Nat.le_add_left ..)
  have t : peso k x≤w := by
    by_contra! v
    exact v.ne ((tope r l g v.le).2.symm)
  have v : k<d := by
    by_contra! h
    have u := l.antisymm h
    subst k
    have e := limite (show Firma d x (peso d x) (iterar d x) from ⟨b,rfl,rfl⟩)
    exact (e.trans_le (Nat.pow_le_pow_right (by decide) t)).not_ge z
  exact ⟨lt_of_not_ge fun s=>v.ne (tope r l g s).1,v⟩

end CodexBAvocetasElPesoDeUnAntecesorInterior
#print axioms CodexBAvocetasElPesoDeUnAntecesorInterior.tope
#print axioms CodexBAvocetasElPesoDeUnAntecesorInterior.corto
