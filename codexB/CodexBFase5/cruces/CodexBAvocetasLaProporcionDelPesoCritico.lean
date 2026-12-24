import CodexBAvocetasElBinomioConSuPropioPeso
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- Codex B · R1325 · Avocetas. Los dos exponentes que encierran una potencia fijan la proporción límite. -/
namespace CodexBAvocetasLaProporcionDelPesoCritico
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas)
open CodexBAvocetasLasListasQueSeCuentan (records pendientes cotas)
open CodexBAvocetasElPrimerPesoQueCompensaLaAltura (umbral central ley suficiente piso techo posible positivo)
open CodexBAvocetasSinMargenDeAltura (factor minimo mismo_piso)
open CodexBAvocetasDosCotasAlrededorDelMismoBinomial (arriba ambas razon)
open Finset
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElTerminoMayorDelBinomio (termino mayor)
open CodexBAvocetasElBinomioConSuPropioPeso (dos dentro)
open Filter Topology

noncomputable def alfa := Real.log 2 / Real.log 3

noncomputable def fraccion (d : ℕ) := (umbral d:ℝ)/d

theorem interior : 0<alfa ∧ alfa<1 := by
  have a : 0<Real.log 2 := Real.log_pos (by norm_num)
  have b : 0<Real.log 3 := Real.log_pos (by norm_num)
  exact ⟨div_pos a b,(div_lt_one b).mpr (Real.log_lt_log (by norm_num) (by norm_num))⟩

theorem acota (d : ℕ) :
    d*Real.log 2≤umbral d*Real.log 3 ∧ umbral d*Real.log 3≤d*Real.log 2+Real.log 3 := by
  have l : (2:ℝ)^d≤3^umbral d := by exact_mod_cast suficiente d
  have h : 3^umbral d≤2^d*3 := by
    by_cases v : umbral d=0
    · rw [v,pow_zero]
      have a : 0<2^d := by positivity
      omega
    have a : 3^(umbral d-1)<2^d := Nat.pow_lt_of_lt_clog (by
      change umbral d-1<umbral d
      omega)
    have b := Nat.mul_le_mul_right 3 a.le
    rwa [←pow_succ,Nat.sub_add_cancel (by omega : 1≤umbral d)] at b
  have t : (3:ℝ)^umbral d≤2^d*3 := by exact_mod_cast h
  have a := Real.log_le_log (by positivity) l
  have b := Real.log_le_log (by positivity) t
  rw [Real.log_pow,Real.log_pow] at a
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at b
  exact ⟨a,b⟩

theorem cerca (l : 0<d) : alfa≤fraccion d ∧ fraccion d≤alfa+1/d := by
  have a : 0<(d:ℝ) := by exact_mod_cast l
  have b : 0<Real.log 3 := Real.log_pos (by norm_num)
  unfold alfa fraccion
  obtain ⟨h,t⟩ := acota d
  constructor
  · rw [div_le_div_iff₀ b a]
    rwa [mul_comm]
  field_simp
  linarith

theorem limite : Tendsto fraccion atTop (𝓝 alfa) := by
  have t : Tendsto (fun d:ℕ=>alfa+1/(d:ℝ)) atTop (𝓝 alfa) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add alfa
  exact tendsto_const_nhds.squeeze' t
    (eventually_atTop.2 ⟨1,fun _ l=>(cerca l).1⟩)
    (eventually_atTop.2 ⟨1,fun _ l=>(cerca l).2⟩)

end CodexBAvocetasLaProporcionDelPesoCritico
#print axioms CodexBAvocetasLaProporcionDelPesoCritico.interior
#print axioms CodexBAvocetasLaProporcionDelPesoCritico.acota
#print axioms CodexBAvocetasLaProporcionDelPesoCritico.cerca
#print axioms CodexBAvocetasLaProporcionDelPesoCritico.limite
