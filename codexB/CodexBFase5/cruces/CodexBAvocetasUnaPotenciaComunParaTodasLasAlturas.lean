import CodexBAvocetasTantasAlturasComoSeQuiera

/- Codex B · R1546 · Avocetas. Se elige una única longitud de subida para que todas las bajadas caigan entre la mitad y el total del peso buscado. -/
namespace CodexBAvocetasUnaPotenciaComunParaTodasLasAlturas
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
open CodexBAvocetasUnConjuntoDeAlturasCompatibles (valor Lista mueve cantidad sube agrega)
open CodexBAvocetasTantasAlturasComoSeQuiera (Juntas muchas)

def Alineadas (P : Finset ℕ) (K R : ℕ) :=
  ∀e∈P,2≤e ∧ ∃k≤K,2^e≡1 [MOD 3^k] ∧
    (3/2:ℝ)^R<valor k e ∧ valor k e<2*(3/2:ℝ)^R

theorem final (g : Juntas P K α β) :
    ∃R,Alineadas (mueve P (periodo K)) K R := by
  obtain ⟨_,q,_,u,v⟩ := g
  have p : 2≤periodo K := by
    have a : 0<3^K := by positivity
    unfold periodo
    omega
  have b : (1:ℝ)<β :=
    (one_le_pow₀ (by norm_num : (1:ℝ)≤3/2)).trans_lt u
  have a : 1≤β*(2:ℝ)^(periodo K)/2 := by
    have w := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) p
    have h := mul_le_mul_of_nonneg_left w (le_trans zero_le_one b.le)
    linarith only [b,h]
  obtain ⟨r,l,h⟩ := exists_nat_pow_near a (by norm_num : (1:ℝ)<3/2)
  have t : (3/2:ℝ)^(r+1)<α*2^(periodo K) := by
    have f := mul_lt_mul_of_pos_right q (by positivity : (0:ℝ)<2^(periodo K))
    rw [pow_succ]
    linarith only [f,l]
  have z := sube v 1 (le_refl K)
  rw [mul_one] at z
  refine ⟨r+1,fun e d=>?_⟩
  obtain ⟨k,i,j,y,w⟩ := z e d
  refine ⟨?_,k,i,j,t.trans y,w.trans ?_⟩
  · obtain ⟨x,_,rfl⟩ := mem_image.mp d
    omega
  linarith only [h]

theorem alinea (m : ℕ) : ∃P : Finset ℕ,P.card=m ∧ ∃K R,Alineadas P K R := by
  obtain ⟨P,t,K,α,β,g⟩ := muchas m
  exact ⟨mueve P (periodo K),(cantidad ..).trans t,K,final g⟩

end CodexBAvocetasUnaPotenciaComunParaTodasLasAlturas
#print axioms CodexBAvocetasUnaPotenciaComunParaTodasLasAlturas.final
#print axioms CodexBAvocetasUnaPotenciaComunParaTodasLasAlturas.alinea
