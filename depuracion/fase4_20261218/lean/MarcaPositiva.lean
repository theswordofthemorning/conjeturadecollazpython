import FechaComun

/- Si hay una clase distinta, su densidad entre los parámetros es positiva.
   Sumar por enteros y después por fechas evita elegir un reloj para cada uno. -/
namespace DosImpares
open Finset Filter Topology CollatzLocal IgualdadIdentitaria Raices
open scoped Classical
noncomputable section
variable {u r b j t x B : ℕ}

def fuera := Color (fun m => 1 < m)
def masa := ley (fun m => 1 < m)

theorem fuera_no_llega (h : fuera x) : ¬ LlegaA1 x := by
  obtain ⟨m,hm,hg,he⟩ := h
  exact fun a => hg.not_ge (hm.2 1 (by decide)
    (identicos_trans (identicos_symm he) ((llega_a_1_iff x).mp a)))

theorem positiva (hc : ¬ Collatz) : 0 < masa := by
  apply Raices.soporte.mpr
  unfold Collatz at hc
  push Not at hc
  obtain ⟨x,hx,ha⟩ := hc
  obtain ⟨m,hm,he,_⟩ := Raices.existe hx
  refine ⟨m,hm,?_⟩
  have e : m ≠ 1 := fun h => ha ((llega_a_1_iff x).mpr (h ▸ he))
  have := hm.1
  omega

def proporcion (u r b : ℕ) : ℝ :=
  (#{t ∈ range (2^b) | fuera (u*t+r)}:ℝ) / ((2^b:ℕ):ℝ)

theorem muchos (hc : ¬ Collatz) (hu : 0<u) (r : ℕ) :
    ∀ᶠ b in atTop, masa/2 < proporcion u r b := by
  have l : Tendsto (proporcion u r) atTop (𝓝 masa) :=
    (Raices.limite (fun m => 1<m) u r hu).comp
      (tendsto_pow_atTop_atTop_of_one_lt (show 1<(2:ℕ) by decide))
  exact l.eventually (lt_mem_nhds (half_lt_self (positiva hc)))

def fechas (B : ℕ) := Ico (12*B) (128*B)

theorem por_columna (hu : 0<u) (hr : 0<r) (hB : u+r≤B) (hb : b<2*B) :
    14*(B:ℝ)*proporcion u r b ≤ ∑ j ∈ fechas B, frecuencia u r b j := by
  have aux (t : ℕ) (ht : t ∈ (range (2^b)).filter (fun t => fuera (u*t+r))) :
      14*(B:ℝ) ≤ ∑ j ∈ fechas B, if Marca (u*t+r) j then (1:ℝ) else 0 := by
    obtain ⟨ht,h⟩ := mem_filter.mp ht
    have c := bloque (by omega : 0<u*t+r)
      ((tamano (mem_range.mp ht) hu r).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : b+(u+r)≤2*(2*B))))
      (fuera_no_llega h) (by omega)
    rw [←mul_assoc,←mul_assoc,←mul_assoc] at c
    rw [sum_boole]
    exact_mod_cast c
  unfold proporcion frecuencia
  rw [←sum_div,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have le := sum_le_sum aux
  rw [sum_const,nsmul_eq_mul,mul_comm] at le
  apply le.trans
  calc
    _ ≤ ∑ t ∈ range (2^b), ∑ j ∈ fechas B, if Marca (u*t+r) j then (1:ℝ) else 0 := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        exact fun _ _ _ => sum_nonneg fun _ _ => by split <;> norm_num
    _ = _ := by rw [sum_comm]; simp only [sum_boole]

theorem inferior (hc : ¬ Collatz) (hu : 0<u) (hr : 0<r) :
    ∀ᶠ B : ℕ in atTop, 7*(B:ℝ)^2*masa ≤
      ∑ j ∈ fechas B, ∑ b ∈ ancho j, frecuencia u r b j := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (muchos hc hu r)
  filter_upwards [eventually_ge_atTop (max K (u+r))] with B hB
  have h (b : ℕ) (hb : b ∈ Ico B (2*B)) :
      7*(B:ℝ)*masa ≤ ∑ j ∈ fechas B, frecuencia u r b j := by
    obtain ⟨hl,hh⟩ := mem_Ico.mp hb
    apply le_trans _ (por_columna hu hr (le_of_max_le_right hB) hh)
    have c := mul_le_mul_of_nonneg_left (hK b ((le_of_max_le_left hB).trans hl)).le
      (show 0 ≤ 14*(B:ℝ) by positivity)
    linarith only [c]
  calc
    _ = ∑ _b ∈ Ico B (2*B), 7*(B:ℝ)*masa := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*B-B=B by omega]
      ring
    _ ≤ _ := (sum_le_sum h).trans (by
      rw [sum_comm]
      refine sum_le_sum fun j hj => sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => no_negativa _ _ _ _
      intro b hb
      have := mem_Ico.mp hj
      have := mem_Ico.mp hb
      exact mem_Ico.mpr ⟨by omega,by omega⟩)

theorem bruto (u r j : ℕ) :
    ∑ b ∈ ancho j, frecuencia u r b j ≤ (j:ℝ)/6 := by
  have f (b : ℕ) (_ : b ∈ ancho j) : frecuencia u r b j ≤ 1 := by
    unfold frecuencia
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (card_filter_le _ _).trans (card_range _).le
  refine (sum_le_sum f).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one,le_div_iff₀ (by norm_num)]
  exact_mod_cast (show #(ancho j)*6 ≤ j by unfold ancho; rw [Nat.card_Ico]; omega)

def vistas (u r B : ℕ) := (fechas B).filter fun j => masa/4096 < lecturaUnica u r j

theorem superior (hu : 0 < masa) (u r B : ℕ) :
    ∑ j ∈ fechas B, ∑ b ∈ ancho j, frecuencia u r b j ≤
      116*(B:ℝ)*(128*B*(masa/4096)) + (#(vistas u r B):ℝ)*(128*B/6) := by
  have a (j : ℕ) (hj : j ∈ fechas B) :
      ∑ b ∈ ancho j, frecuencia u r b j ≤ 128*(B:ℝ)*(masa/4096)+
        if masa/4096 < lecturaUnica u r j then 128*(B:ℝ)/6 else 0 := by
    have := mem_Ico.mp hj
    have p : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
    have m : (j:ℝ)≤128*B := by exact_mod_cast this.2.le
    split
    · exact (bruto u r j).trans ((div_le_div_of_nonneg_right m (by norm_num)).trans
        (le_add_of_nonneg_left (by positivity)))
    · rename_i h
      rw [add_zero]
      have z := not_lt.mp h
      unfold lecturaUnica at z
      rw [div_le_iff₀ p,mul_comm] at z
      exact z.trans (mul_le_mul_of_nonneg_right m (by positivity))
  refine (sum_le_sum a).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul]
  have e : #(fechas B)=116*B := by unfold fechas; rw [Nat.card_Ico]; omega
  rw [e,Nat.cast_mul,Nat.cast_ofNat]
  exact le_rfl

theorem presencia (hc : ¬ Collatz) (hu : 0<u) (hr : 0<r) :
    ∀ᶠ B : ℕ in atTop, (B:ℝ)*masa/8 < (#(vistas u r B):ℝ) := by
  have p := positiva hc
  filter_upwards [inferior hc hu hr,eventually_gt_atTop 0] with B hB hb
  have t := hB.trans (superior p u r B)
  have q : (0:ℝ)<B := by exact_mod_cast hb
  by_contra! e
  have a := mul_le_mul_of_nonneg_right e (show (0:ℝ)≤128*B/6 by positivity)
  linarith only [t,a,show 0<(B:ℝ)^2*masa by positivity]

theorem hay_fecha (hc : ¬ Collatz) (hu : 0<u) (hr : 0<r) :
    ∀ᶠ B : ℕ in atTop, ∃ j ∈ fechas B, masa/4096 < lecturaUnica u r j := by
  have p := positiva hc
  filter_upwards [presencia hc hu hr] with B hb
  have h : 0 < #(vistas u r B) := by
    exact_mod_cast lt_of_le_of_lt (show (0:ℝ)≤B*masa/8 by positivity) hb
  obtain ⟨j,hj⟩ := card_pos.mp h
  exact ⟨j,mem_filter.mp hj⟩

theorem criterio (hu : 0<u) (hr : 0<r) :
    Collatz ↔ Tendsto (lecturaUnica u r) atTop (𝓝 0) := by
  refine ⟨fun h => de_collatz h hu hr, fun h => ?_⟩
  by_contra hc
  have p := positiva hc
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds
    (show 0<masa/4096 by positivity)))
  obtain ⟨B,hB,j,hj,f⟩ := ((eventually_ge_atTop K).and (hay_fecha hc hu hr)).exists
  have := mem_Ico.mp hj
  exact (hK j (by omega)).not_ge f.le

#print axioms positiva
#print axioms inferior
#print axioms presencia
#print axioms hay_fecha
#print axioms criterio
end
end DosImpares
