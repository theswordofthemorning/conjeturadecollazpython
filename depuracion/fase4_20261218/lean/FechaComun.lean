import DosImpares

/- Una fecha común J. En cada muestra se lee sólo el resto 3 módulo 4.
   Cada b aporta una frecuencia entre las primeras 2^b entradas. -/
namespace DosImpares
open Finset Filter Topology CollatzLocal IgualdadIdentitaria Lector Raices
open scoped Classical
noncomputable section
variable {u r b j t x B : ℕ}

def ancho (j : ℕ) := Ico (j/128) (j/6)

def frecuencia (u r b j : ℕ) : ℝ :=
  (#{t ∈ range (2^b) | Marca (u*t+r) j}:ℝ) / ((2^b:ℕ):ℝ)

def lecturaUnica (u r j : ℕ) : ℝ :=
  (∑ b ∈ ancho j, frecuencia u r b j) / j

theorem no_negativa (u r b j : ℕ) : 0 ≤ frecuencia u r b j := by
  unfold frecuencia
  positivity

def Rapido (x : ℕ) := Acierta x (Lector.largo x) (doble x) (doble x)

theorem lectura_rapida (hu : 0<u) (r : ℕ) :
    Tendsto (fun b : ℕ => (#{t ∈ range (2^b) | Rapido (u*t+r)}:ℝ)/((2^b:ℕ):ℝ))
      atTop (𝓝 1) := by
  have a : Ceiling.CommonDensity Rapido 1 :=
    Lector.lleno (Lector.encuentra Lector.basta crece_doble crece_doble)
  exact (a u r hu).comp (tendsto_pow_atTop_atTop_of_one_lt (show 1<(2:ℕ) by decide))

theorem tamano (ht : t<2^b) (hu : 0<u) (r : ℕ) : u*t+r<2^(b+(u+r)) := by
  have p := Nat.mul_lt_mul_of_pos_left ht hu
  have q := Nat.le_mul_of_pos_right r (show 0<2^b by positivity)
  rw [pow_add,mul_comm (2^b)]
  refine lt_trans ?_ (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_two_pow_self (n:=u+r)) (show 0<2^b by positivity))
  rw [add_mul]
  omega

theorem rapido_sin_marca (hc : Collatz) (hp : 0<x) (hx : x < 2^(b+(u+r)))
    (hb : 20*(u+r+1)≤b) (hj : 6*b≤j) (ha : Rapido x) : ¬ Marca x j := by
  let a := Lector.largo x
  let d := doble x
  have hm : Minimo (Lector.leer x a d d) := ha.1
  have un : Lector.leer x a d d = 1 := by
    have e := hm.2 1 (by decide) ((llega_a_1_iff _).mp (hc _ hm.1))
    exact Nat.le_antisymm e hm.1
  have mem := leido (show Lector.leer x a d d ≠ 0 by omega)
  rw [un] at mem
  obtain ⟨_,_,i,hi,k,_,he⟩ := Lector.lectura.mp mem
  rw [←Raices.reloj,←Raices.reloj] at he
  have q : ∃ z≤2, camino (i+z) x=1 := by
    rcases ciclo_del_uno k with h|h|h
    · exact ⟨0,by decide,he.trans h⟩
    · refine ⟨2,by decide,?_⟩
      rw [camino_suma,he,h]
      rfl
    · refine ⟨1,by decide,?_⟩
      rw [camino_suma,he,h]
      rfl
  obtain ⟨z,hz,ez⟩ := q
  have hlog := Nat.log_lt_of_lt_pow hp.ne' hx
  unfold a Lector.largo at hi
  apply clasico_basta hp (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega : b+(u+r)≤2*b)))
    _ hj ez
  omega

theorem uniformidad (hc : Collatz) (hu : 0<u) (hr : 0<r) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ b : ℕ in atTop, ∀ j, 6*b≤j → frecuencia u r b j ≤ ε := by
  have l := (lectura_rapida hu r).eventually (lt_mem_nhds (show 1-ε < (1:ℝ) by linarith))
  filter_upwards [l,eventually_ge_atTop (20*(u+r+1))] with b ha hb
  intro j hj
  have s : (range (2^b)).filter (fun t => Marca (u*t+r) j) ⊆
      (range (2^b)).filter (fun t => ¬ Rapido (u*t+r)) := by
    intro t ht
    obtain ⟨ht,h⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,fun hh => rapido_sin_marca hc (by omega)
      (tamano (mem_range.mp ht) hu r) hb hj hh h⟩
  have a := card_le_card s
  have c := card_filter_add_card_filter_not (s:=range (2^b)) (fun t => Rapido (u*t+r))
  rw [card_range] at c
  have p : (0:ℝ)<(↑(2^b:ℕ):ℝ) := by positivity
  unfold frecuencia
  rw [div_le_iff₀ p]
  rw [lt_div_iff₀ p] at ha
  have f : (#{t ∈ range (2^b) | Marca (u*t+r) j}:ℝ) +
      (#{t ∈ range (2^b) | Rapido (u*t+r)}:ℝ) ≤ (↑(2^b:ℕ):ℝ) := by exact_mod_cast
        (show #{t ∈ range (2^b) | Marca (u*t+r) j}+
          #{t ∈ range (2^b) | Rapido (u*t+r)} ≤ 2^b by omega)
  linarith only [ha,f]

theorem de_collatz (hc : Collatz) (hu : 0<u) (hr : 0<r) :
    Tendsto (lecturaUnica u r) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨K,hK⟩ := eventually_atTop.1 (uniformidad hc hu hr (half_pos he))
  filter_upwards [eventually_ge_atTop (128*K+1)] with j hj
  have p : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  have g : 0 ≤ lecturaUnica u r j :=
    div_nonneg (sum_nonneg fun b _ => no_negativa _ _ _ _) p.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg g]
  apply lt_of_le_of_lt _ (half_lt_self he)
  unfold lecturaUnica
  rw [div_le_iff₀ p]
  refine (sum_le_sum (g:=fun _ => ε/2) ?_).trans ?_
  · intro b hb
    have := mem_Ico.mp hb
    exact hK b (by omega) j (by omega)
  rw [sum_const,nsmul_eq_mul,mul_comm (ε/2)]
  apply mul_le_mul_of_nonneg_right _ (half_pos he).le
  exact_mod_cast (show #(ancho j) ≤ j by unfold ancho; rw [Nat.card_Ico]; omega)

#print axioms rapido_sin_marca
#print axioms de_collatz
end
end DosImpares
