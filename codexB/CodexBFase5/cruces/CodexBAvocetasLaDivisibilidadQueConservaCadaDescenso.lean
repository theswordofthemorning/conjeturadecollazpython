import CodexBAvocetasAjustarElPasoPorUnMultiplo

/- Codex B · R1543 · Avocetas. Un desplazamiento común múltiplo de dos por tres a la K conserva simultáneamente la condición ternaria de todos los índices de peso hasta K. -/
namespace CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso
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

def periodo (K : ℕ) : ℕ := 2*3^K

theorem base (K : ℕ) : ∃q,2^periodo K=1+3^(K+1)*q := by
  induction K with
  | zero => exact ⟨1,by decide⟩
  | succ K ih =>
    obtain ⟨q,t⟩ := ih
    have e : periodo (K+1)=periodo K*3 := by rw [periodo,periodo,pow_succ,mul_assoc]
    refine ⟨q+3*3^K*q^2+3*(3^K)^2*q^3,?_⟩
    rw [e,pow_mul,t,pow_succ 3 (K+1),pow_succ 3 K]
    ring

theorem cumple (h : k≤K) (t : ℕ) : 2^(periodo K*t)≡1 [MOD 3^k] := by
  obtain ⟨q,e⟩ := base K
  have a : 2^periodo K≡1 [MOD 3^(K+1)] := by
    rw [e]
    exact Nat.add_mul_mod_self_left ..
  rw [pow_mul]
  simpa using (Nat.ModEq.of_dvd (pow_dvd_pow 3 (Nat.le_succ_of_le h)) a).pow t

theorem conserva (h : k≤K) (q : 2^e≡1 [MOD 3^k]) (t : ℕ) :
    2^(e+periodo K*t)≡1 [MOD 3^k] := by
  rw [pow_add]
  simpa using q.mul (cumple h t)

end CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso
#print axioms CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso.base
#print axioms CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso.cumple
#print axioms CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso.conserva
