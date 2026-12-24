import CodexBAvocetasElDesfaseDeUnaLlegada

/- Codex B · R1362 · Avocetas. Una sola órbita inyectiva deja índices permanentes arbitrariamente grandes en su misma clase. -/
namespace CodexBAvocetasUnaFugaDariaInfinitasRamas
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
open CodexBAvocetasRamasDeCerosYOrbitasInyectivas (rama fuga dual)
open CodexBAvocetasElDesfaseDeUnaLlegada (finitos)

theorem cola_libre (v : Libre n) (t : ℕ) : Libre (iterar t n) := by
  intro i j h
  change iterar i (iterar t n)=iterar j (iterar t n) at h
  rw [←sumar,←sumar] at h
  exact Nat.add_left_cancel (show t+i=t+j from v h)

theorem sin_tope (p : 0<n) (v : Libre n) (M : ℕ) :
    ∃x>M, Alcanza n x ∧ Permanente x := by
  obtain ⟨t,h⟩ := finitos v M
  obtain ⟨x,_,b,u,_⟩ := extrae (BasesPadres.positivo t n p) (cola_libre v t)
  have a : M<x := lt_of_not_ge (fun l=>h t le_rfl x l b)
  exact ⟨x,a,encadena ⟨t,0,Nat.zero_le _,by rw [iterar]⟩ b,u⟩

theorem techo :
    (∀n,0<n → ¬Libre n) ↔ ∃M, ∀x>M, ¬Permanente x := by
  constructor
  · intro h
    exact ⟨0,fun x p b=>h _ p (inyectiva p b)⟩
  rintro ⟨M,h⟩ n p v
  obtain ⟨x,l,_,a⟩ := sin_tope p v M
  exact h x l a

end CodexBAvocetasUnaFugaDariaInfinitasRamas
#print axioms CodexBAvocetasUnaFugaDariaInfinitasRamas.cola_libre
#print axioms CodexBAvocetasUnaFugaDariaInfinitasRamas.sin_tope
#print axioms CodexBAvocetasUnaFugaDariaInfinitasRamas.techo
