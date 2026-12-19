import BandaComun
import Level.Five.ClockCount

/-!
  La densidad de la banda impar de Banthia es exactamente un tercio del
  peso de la clase de 1. Se respetan los dos extremos abiertos para todo N.
-/
namespace Raices.Banda
open Finset Filter Topology CollatzLocal CollatzLocal.Five
open IgualdadIdentitaria CollatzPosDens.Level.FixedTime
open scoped Classical

def Cumple (x : ℕ) : Prop :=
  ReachWithin collatz 1 x ⌊(10.42818:ℝ)*Real.log x⌋₊ ∧
  ReachWithin collatzAccel 1 (oddPart x) ⌊(3.47606:ℝ)*Real.log x⌋₊

noncomputable def impares (M : ℕ) := (range M).filter (fun i => Cumple (2*i+1))

theorem comun :
    Tendsto (fun M : ℕ => (#(impares M):ℝ)/M) atTop (𝓝 (atomo 1)) := by
  obtain ⟨p,hp⟩ := time_limits_free
  have e : p = atomo 1 := by
    have h := destino 2 1 (by decide)
    simp only [IgualdadIdentitaria.LlegaA1,reloj] at h
    exact tendsto_nhds_unique (hp 2 1 (by decide)).1 h
  rw [← e]
  refine (hp 2 1 (by decide)).2.congr' (Eventually.of_forall fun n => ?_)
  unfold impares Cumple
  congr 3
  ext i
  simp only [mem_filter]

theorem version (N : ℕ) : clockBand N = BandaComun.intervalo Cumple N := by
  ext x
  simp only [clockBand,BandaComun.intervalo,mem_filter]
  unfold Cumple
  by_cases h : Odd x
  · rw [oddPart_of_odd h]
  simp [h]

theorem exacta (N : ℕ) :
    #(clockBand N) + #(impares ((N+3)/6)) = #(impares (N/2)) := by
  rw [version]
  exact BandaComun.exacta _

theorem escala (d s : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (#(impares ((n+s)/d)):ℝ)/n) atTop (𝓝 (atomo 1 / d)) :=
  BandaComun.escala (F:=Cumple) comun d s hd

theorem limite_banda :
    Tendsto (fun N : ℕ => (#(clockBand N):ℝ)/N) atTop (𝓝 (atomo 1/3)) := by
  simp only [version]
  exact BandaComun.limite_banda comun

theorem cota {P : ℕ} (h : ∀ᶠ N : ℕ in atTop, N ≤ 2^P * #(clockBand N)) :
    3 ≤ (2:ℝ)^P * atomo 1 := by
  have he : 1 ≤ (2:ℝ)^P * (atomo 1/3) := by
    apply ge_of_tendsto (limite_banda.const_mul ((2:ℝ)^P))
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with N hn hp
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hn
  linarith only [he]

#print axioms comun
#print axioms exacta
#print axioms limite_banda
#print axioms cota
end Raices.Banda
