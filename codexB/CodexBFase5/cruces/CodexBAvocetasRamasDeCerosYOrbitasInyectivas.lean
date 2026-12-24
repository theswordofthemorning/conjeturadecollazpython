import CodexBAvocetasUnaRepeticionDescartaLaRama

/- Codex B · R1360 · Avocetas. Una clase positiva se escapa si y sólo si el árbol tiene en ella una rama que acaba en ceros. -/
namespace CodexBAvocetasRamasDeCerosYOrbitasInyectivas
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (arbol caracteriza)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasSetentaYNueveParaLosReciprocos (total)
open IgualdadIdentitaria (Identicos identicos_refl identicos_symm identicos_trans)
open CodexBIdentidad (shortcut)
open Finset Filter Topology
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaCoordenadaDeCadaVisita (escala normal positiva inicio cociente cola base sube)
open CodexBAvocetasElProductoNormalizadoDePerdices (cota)
open CodexBAvocetasLaCoordenadaLimiteDeUnaFuga (punto limite cotas positivo)
open CodexBAvocetasCompararDosCoordenadasPorUnaLlegada (hereda misma compara)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza refl misma_clase encadena positiva_x limite_x)
open CodexBAvocetasElMenorPuntoDisponible (Minimo candidato elige acotado)
open CodexBAvocetasElIndiceQueNuncaSeDescarta (Permanente permanece extrae)
open CodexBAvocetasUnaRepeticionDescartaLaRama (libre inyectiva)

theorem rama (x : ℕ) : Permanente x ↔ ∀d,Elegida d (x%2^d) :=
  forall_congr' fun _=>test ..

theorem clase (p : 0<n) :
    Libre n ↔ ∃x, 0<x ∧ Alcanza n x ∧ ∀d,Elegida d (x%2^d) := by
  constructor
  · intro h
    obtain ⟨x,u,t,b,_⟩ := extrae p h
    exact ⟨x,u,t,(rama x).mp b⟩
  rintro ⟨x,u,t,b⟩
  exact hereda (inyectiva u ((rama x).mpr b)) (identicos_symm (misma_clase t))

theorem fuga :
    (∃n,0<n ∧ Libre n) ↔ ∃x,0<x ∧ Permanente x := by
  constructor
  · rintro ⟨n,p,h⟩
    obtain ⟨x,u,_,b,_⟩ := extrae p h
    exact ⟨x,u,b⟩
  rintro ⟨x,p,h⟩
  exact ⟨x,p,inyectiva p h⟩

theorem dual :
    (∀n,0<n → ¬Libre n) ↔ ∀x,0<x → ∃d,¬Elegida d x := by
  have h := not_congr fuga
  push Not at h
  simpa only [Permanente,not_forall] using h

end CodexBAvocetasRamasDeCerosYOrbitasInyectivas
#print axioms CodexBAvocetasRamasDeCerosYOrbitasInyectivas.rama
#print axioms CodexBAvocetasRamasDeCerosYOrbitasInyectivas.clase
#print axioms CodexBAvocetasRamasDeCerosYOrbitasInyectivas.fuga
#print axioms CodexBAvocetasRamasDeCerosYOrbitasInyectivas.dual
