import CodexBAvocetasLaListaDeAntecesores

/- Codex B · R1260 · Avocetas. En una visita cualquiera, el cociente binario de entrada y el ternario de salida son idénticos. El resto da una firma ordinaria. -/
namespace CodexBAvocetasLosDosCocientesDeUnaVisita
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

theorem corta (k x : ℕ) :
    Firma k (x%2^k) (peso k x) (iterar k (x%2^k)) := by
  have a := alzar k (x%2^k) (x/2^k)
  rw [Nat.mod_add_div] at a
  exact ⟨Nat.mod_lt _ (by positivity),a.2.symm,rfl⟩

theorem divide (k x : ℕ) :
    iterar k x%3^peso k x=iterar k (x%2^k) ∧ iterar k x/3^peso k x=x/2^k := by
  have f := corta k x
  have h := baja f (x/2^k)
  rw [Nat.mod_add_div] at h
  have u := limite f
  have p : 0<3^peso k x := by positivity
  rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u,Nat.add_mul_div_left _ _ p,
    Nat.div_eq_of_lt u,zero_add]
  exact ⟨rfl,rfl⟩

theorem inversa (h : peso k x=u) (g : iterar k x=z) :
    Firma k (x%2^k) u (z%3^u) ∧ z/3^u=x/2^k := by
  subst u z
  rw [(divide k x).1]
  exact ⟨corta k x,(divide k x).2⟩

theorem sube (f : Firma k i u (z%3^u)) :
    iterar k (i+2^k*(z/3^u))=z ∧ peso k (i+2^k*(z/3^u))=u := by
  rw [baja f,Nat.mod_add_div,(alzar ..).2,f.cuenta]
  exact ⟨rfl,rfl⟩

end CodexBAvocetasLosDosCocientesDeUnaVisita
#print axioms CodexBAvocetasLosDosCocientesDeUnaVisita.corta
#print axioms CodexBAvocetasLosDosCocientesDeUnaVisita.divide
#print axioms CodexBAvocetasLosDosCocientesDeUnaVisita.inversa
#print axioms CodexBAvocetasLosDosCocientesDeUnaVisita.sube
