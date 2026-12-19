import Signos

/-! Densidad natural exacta. Al fijar los bits recorridos desde un
   padre y todas las cifras ternarias consultadas, el signo pendiente
   sigue teniendo las dos posibilidades con la misma densidad. -/
namespace Letras
open Finset Salidas Reinicios PrecioLateral Filter Topology
noncomputable section
open Classical

theorem limite_saldo {x c : ℕ} (hx : x%3≠0) (hc : c%3=0) (hu : c%2=1) :
    Tendsto (fun N : ℕ => saldo x c N / N) atTop (𝓝 0) := by
  have hlog : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2^k)] with n h
    exact (Nat.log_pow (by decide : 1 < (2:ℕ)) k).symm.le.trans (Nat.log_mono_right h)
  have f : Tendsto (fun k : ℕ => ((k:ℝ)+2) / 2^k) atTop (𝓝 0) := by
    have a := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < 2 by norm_num)
    have b := tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1:ℝ) < 2 by norm_num)
    simpa [div_eq_mul_inv,add_mul] using a.add (b.const_mul 2)
  have g := f.comp hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show
    Tendsto (fun n : ℕ => -(((Nat.log 2 n:ℝ)+2) / 2^Nat.log 2 n)) atTop (𝓝 0) by
      simpa [Function.comp_def] using g.neg) g
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
    have t := discrepancia hx hc hu (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
    have r : |saldo x c n / n| ≤ ((Nat.log 2 n:ℝ)+2) / 2^Nat.log 2 n := by
      rw [abs_div, Nat.abs_cast]
      calc
        _ ≤ ((Nat.log 2 n:ℝ)+2) / n := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          push_cast at t
          linarith
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by exact_mod_cast Nat.pow_log_le_self 2 h.ne')
    first | exact (abs_le.mp r).1 | exact (abs_le.mp r).2

def cuenta (s x c N : ℕ) := #{i ∈ range N | Elige (x+c*i) s}

theorem dos {s x c : ℕ} (hs : s≤1) (hx : x%3≠0) (hc : c%3=0) (N : ℕ) :
    2 * (cuenta s x c N:ℝ) = (N:ℝ) + (if s=1 then 1 else -1)*saldo x c N := by
  let f (i : ℕ) : ℝ := if Elige (x+c*i) s then 1 else 0
  have h (i : ℕ) : 2*f i = 1 + (if s=1 then 1 else (-1:ℝ))*voto (x+c*i) := by
    have r : (c*i)%3=0 := by rw [Nat.mul_mod,hc]; simp
    obtain ⟨l,e⟩ := elige (by omega : (x+c*i)%3≠0)
    have u (b : ℕ) : Elige (x+c*i) b ↔ l=b :=
      ⟨fun q => unico e q,fun eq => eq ▸ e⟩
    have g := indice e
    rcases show s=0 ∨ s=1 by omega with rfl|rfl <;>
      rcases show l=0 ∨ l=1 by omega with rfl|rfl <;> norm_num [f,voto,u]
  have a := sum_congr (rfl : range N=range N) (fun i _ => h i)
  rw [←mul_sum,sum_add_distrib,←mul_sum] at a
  simpa [f,cuenta,saldo] using a

theorem mitad_exacta {s x c : ℕ} (hs : s≤1) (hx : x%3≠0) (hc : c%3=0) (hu : c%2=1) :
    Tendsto (fun N : ℕ => (cuenta s x c N:ℝ) / N) atTop (𝓝 (1/2)) := by
  have a := (limite_saldo hx hc hu).const_mul (if s=1 then (1:ℝ) else -1)
  have b := ((tendsto_const_nhds (x:=(1:ℝ))).add a).div_const 2
  simp only [mul_zero,add_zero] at b
  refine b.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have r := dos hs hx hc n
  have he : (n:ℝ) ≠ 0 := by positivity
  change (1 + (if s=1 then 1 else -1) * (saldo x c n / (n:ℝ))) / 2 = _
  field_simp
  linarith

def cuenta_sitio (s j x u N : ℕ) :=
  #{i ∈ range N | Elige (iterar j (x + 2^j*u*i)) s}

theorem al_cerrar {s j x u : ℕ} (hs : s≤1) (hx : iterar j x%3≠0)
    (hc : u%3=0) (hu : u%2=1) :
    Tendsto (fun N : ℕ => (cuenta_sitio s j x u N:ℝ) / N) atTop (𝓝 (1/2)) := by
  have c : (3^peso j x*u)%3=0 := by rw [Nat.mul_mod _ u,hc]; simp
  have a : (3^peso j x*u)%2=1 := Cota.impar _ _ hu
  have he : cuenta_sitio s j x u = cuenta s (iterar j x) (3^peso j x*u) := by
    funext N
    unfold cuenta_sitio cuenta
    simp only [Nat.mul_assoc, (alzar _ _ _).1]
  rw [he]
  exact mitad_exacta hs hx c a

end
#print axioms limite_saldo
#print axioms dos
#print axioms mitad_exacta
#print axioms al_cerrar
end Letras
