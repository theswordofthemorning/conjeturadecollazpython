import CodexBAvocetasNadieSeAdelantaDuranteLaSubida

/- Codex B · R1541 · Avocetas. En toda sucesión de razones entre dos tercios y uno hay dos términos ordenados cuyo cociente acerca un punto positivo a sí mismo dentro del intervalo dado. -/
namespace CodexBAvocetasDosRazonesCasiIguales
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

theorem junta {v : ℕ → ℝ} (t : ∀i,v i∈Set.Icc (2/3:ℝ) 1)
    (l : α<γ) (h : γ<β) : ∃i j,i<j ∧ α<γ*(v j/v i) ∧ γ*(v j/v i)<β := by
  obtain ⟨c,u,φ,q,z⟩ := isCompact_Icc.tendsto_subseq t
  have p : 0<c := (by norm_num : (0:ℝ)<2/3).trans_le u.1
  have a := z.comp (tendsto_add_atTop_nat 1)
  have g : Tendsto (fun n=>γ*(v (φ (n+1))/v (φ n))) atTop (𝓝 γ) := by
    have s := (a.div z p.ne').const_mul γ
    rw [div_self p.ne',mul_one] at s
    exact s
  obtain ⟨n,w⟩ := (g.eventually (Ioo_mem_nhds l h)).exists
  exact ⟨_,_,q (Nat.lt_succ_self n),w⟩

theorem razon (M i : ℕ) : ∃p : ℕ,(3/2:ℝ)^p/2^(M*i)∈Set.Icc (2/3:ℝ) 1 := by
  obtain ⟨p,q,t⟩ := exists_nat_pow_near (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=M*i))
    (by norm_num : (1:ℝ)<3/2)
  refine ⟨p,?_⟩
  rw [Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),one_mul]
  rw [pow_succ] at t
  exact ⟨by linarith only [t],q⟩

end CodexBAvocetasDosRazonesCasiIguales
#print axioms CodexBAvocetasDosRazonesCasiIguales.junta
#print axioms CodexBAvocetasDosRazonesCasiIguales.razon
