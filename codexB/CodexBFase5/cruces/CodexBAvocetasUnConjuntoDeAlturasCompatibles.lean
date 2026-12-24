import CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso

/- Codex B · R1544 · Avocetas. Desplazar simultáneamente las alturas conserva sus congruencias y multiplica todos los pesos por un único factor. -/
namespace CodexBAvocetasUnConjuntoDeAlturasCompatibles
open Salidas (T iterar sumar)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLaFechaDelSocioSePuedeCortar (Espera)
open CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta (Estima riesgos fuera)
open CodexBAvocetasUnCorteExplicitoParaCualquierPrecision (corte)
open CodexBAvocetasElOrdenEntreDosPendientesDeFechasDistintas (paso seis)
open CodexBAvocetasLaMismaComparacionTrasElTraslado (equivale)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas opuestos)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElErrorDeLosPrimerosBits (diferencia)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida antes pleno)
attribute [local irreducible] Reinicios.peso
open CodexBAvocetasElResiduoDeLaImagenSigueDebajo (corto cero)
open CodexBAvocetasLaFranjaQueExigeUnaSubidaMaxima (franja misma)
open CodexBAvocetasUnaFranjaInaccesibleDesdeMenores (no_llega)
open CodexBAvocetasNadieSeAdelantaDuranteLaSubida (libre)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open Filter Topology
variable {α β γ ε : ℝ}
open CodexBAvocetasDosRazonesCasiIguales (junta razon)
open CodexBAvocetasAjustarElPasoPorUnMultiplo (ajusta)
variable {P Q₀ : Finset ℕ}
open CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso (periodo cumple conserva)

noncomputable def valor (k e : ℕ) := (3/2:ℝ)^k*2^e

def Lista (P : Finset ℕ) (K : ℕ) (α β : ℝ) :=
  ∀e∈P,∃k≤K,2^e≡1 [MOD 3^k] ∧ α<valor k e ∧ valor k e<β

def mueve (P : Finset ℕ) (r : ℕ) := P.image fun e=>e+r

theorem cantidad (P : Finset ℕ) (r : ℕ) : (mueve P r).card=P.card := by
  apply card_image_of_injOn
  intro i _ j _ h
  exact Nat.add_right_cancel h

theorem sube (g : Lista P K α β) (t : ℕ) (h : K≤L) :
    Lista (mueve P (periodo K*t)) L (α*2^(periodo K*t)) (β*2^(periodo K*t)) := by
  intro x l
  obtain ⟨e,a,rfl⟩ := mem_image.mp l
  obtain ⟨k,u,q,v,w⟩ := g e a
  have p : (0:ℝ)<2^(periodo K*t) := by positivity
  refine ⟨k,u.trans h,conserva u q t,?_⟩
  rw [valor,pow_add,←mul_assoc]
  exact ⟨mul_lt_mul_of_pos_right v p,mul_lt_mul_of_pos_right w p⟩

theorem agrega (g : Lista P K α β) (q : α<(3/2:ℝ)^K) (v : (3/2:ℝ)^K<β) :
    Lista (insert 0 P) K α β := by
  intro e a
  rcases mem_insert.mp a with rfl|t
  · exact ⟨K,le_rfl,by rfl,by simpa [valor] using And.intro q v⟩
  exact g e t

end CodexBAvocetasUnConjuntoDeAlturasCompatibles
#print axioms CodexBAvocetasUnConjuntoDeAlturasCompatibles.cantidad
#print axioms CodexBAvocetasUnConjuntoDeAlturasCompatibles.sube
#print axioms CodexBAvocetasUnConjuntoDeAlturasCompatibles.agrega
