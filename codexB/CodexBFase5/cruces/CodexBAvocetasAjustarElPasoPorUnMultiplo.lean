import CodexBAvocetasDosRazonesCasiIguales

/- Codex B · R1542 · Avocetas. Con un salto positivo en e múltiplo de cualquier entero prescrito se puede colocar una potencia nueva de tres medios en el intervalo trasladado. -/
namespace CodexBAvocetasAjustarElPasoPorUnMultiplo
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

theorem sube (p : 0<M) {f : ℕ → ℕ}
    (q : ∀n,(3/2:ℝ)^(f n)/2^(M*n)∈Set.Icc (2/3:ℝ) 1)
    (t : i<j) : f i<f j := by
  have u := (div_le_iff₀ (by positivity)).mp (q i).2
  have l := (le_div_iff₀ (by positivity)).mp (q j).1
  have b := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    (show M*i+1≤M*j from Nat.mul_lt_mul_of_pos_left t p)
  rw [pow_succ] at b
  have g : 0<(2:ℝ)^(M*i) := by positivity
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<3/2)).mp
    (by linarith only [b,g,u,l] : (3/2:ℝ)^(f i)<(3/2:ℝ)^(f j))

theorem ajusta (p : 0<M) (l : α<(3/2:ℝ)^K) (h : (3/2:ℝ)^K<β) :
    ∃t>0,∃s>0,α*2^(M*t)<(3/2:ℝ)^(K+s) ∧ (3/2:ℝ)^(K+s)<β*2^(M*t) := by
  choose f q using razon M
  obtain ⟨i,j,t,a,b⟩ := junta q l h
  have z := sube p q t
  obtain ⟨u,r⟩ := Nat.exists_eq_add_of_le t.le
  obtain ⟨s,w⟩ := Nat.exists_eq_add_of_le z.le
  have e : (3/2:ℝ)^K*(((3/2:ℝ)^(f j)/2^(M*j))/((3/2:ℝ)^(f i)/2^(M*i))) =
      (3/2:ℝ)^(K+s)/2^(M*u) := by
    rw [w,r,mul_add,pow_add,pow_add,pow_add]
    field_simp
  rw [e] at a b
  exact ⟨u,by omega,s,by omega,(lt_div_iff₀ (by positivity)).mp a,
    (div_lt_iff₀ (by positivity)).mp b⟩

end CodexBAvocetasAjustarElPasoPorUnMultiplo
#print axioms CodexBAvocetasAjustarElPasoPorUnMultiplo.sube
#print axioms CodexBAvocetasAjustarElPasoPorUnMultiplo.ajusta
