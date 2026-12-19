import Telescopio

/-!
  Ningún cambio de color en el abanico móvil, con densidad uno. Se
  demuestra con una sola profundidad de prueba para cada corte inicial.
  Esto controla también el coste de subir de escala en el árbol binario.
-/
namespace CapasAltas
open Finset Filter Topology CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open Auditoria Auditoria.Arbol Fuse Fuse.Linear TresPistas
open scoped Classical
noncomputable section
variable {m u h k n a b j D x : ℕ} {F : ℕ → Prop} {p q : Pt} {s : SetP} {δ : ℝ}
local notation "ℓ" => Ritmo.rango

def ancho (k : ℕ) := 2*Listas.tam k
def paleta (k : ℕ) := Listas.abanico (ancho k)
def cambia (F : ℕ → Prop) (u : ℕ) := ∃ p ∈ paleta (ℓ u), ¬(F u ↔ F (lift p u))

theorem crece_tam : Tendsto Listas.tam atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [RelojesLibres.crece.eventually (eventually_ge_atTop (10000*n))] with k h
  change 10000*n≤Nat.log 2 k at h
  exact (Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_right (by decide)
    (by unfold Listas.escala; omega))

theorem tam_pos (k : ℕ) : 1 ≤ Listas.tam k := Nat.one_le_pow _ _ (by decide)

theorem tam_mono : Monotone Listas.tam :=
  fun _ _ he => Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.log_mono_right he))

theorem paleta_mono : Monotone paleta := by
  intro i j he p hp
  have h : ancho i ≤ ancho j := Nat.mul_le_mul_left _ (tam_mono he)
  have h1 := Listas.miembro.mp hp
  exact Listas.miembro.mpr ⟨h1.1.trans h,h1.2.trans_le (Nat.pow_le_pow_right (by decide) h)⟩

theorem cero (k : ℕ) : (0,0) ∈ paleta k :=
  Listas.miembro.mpr ⟨Nat.zero_le _,by positivity⟩

theorem prueba (hf : After m F) (hu : u<2^(k+1)) (j : ℕ) :
    luz (cambia F) u ≤ luz (fun u => u<m*2^j) u+Listas.indica 1 (paleta k) j u := by
  have hi : 0≤Listas.indica 1 (paleta k) j u := by
    unfold Listas.indica;split <;> norm_num
  unfold luz
  by_cases hc : u<m*2^j
  · rw [ite_eq_left hc]; split <;> linarith
  rw [ite_eq_right hc,zero_add]
  split
  · rename_i h
    obtain ⟨p,hp,he⟩ := h
    have hk : ℓ u ≤ k := by
      rcases Nat.eq_zero_or_pos u with h|h
      · simp [h,Ritmo.rango]
      exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow h.ne' hu)
    unfold Listas.indica
    split
    · rename_i h
      have heq : juntas j u (0,0) p := card_le_one.mp h _
        (mem_image_of_mem _ (cero k)) _ (mem_image_of_mem _ (paleta_mono hk hp))
      have hh := Franja.transmite hf (le_of_not_gt hc) heq
      rw [levanta,add_zero] at hh
      exact (he hh).elim
    exact le_rfl
  exact hi

theorem umbral (n m : ℕ) :
    ∑ u ∈ range n, luz (fun u => u<m) u ≤ m := by
  refine (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_add_right n m)) (fun i _ _ => (show 0≤luz (fun u => u<m) i by unfold luz;split <;> norm_num))).trans ?_
  rw [Nat.add_comm n,sum_range_add]
  have ha : (∑ i ∈ range n, luz (fun u => u<m) (m+i)) = 0 :=
    sum_eq_zero fun i hi => by simp [luz]
  rw [ha,add_zero]
  exact (sum_le_sum (s:=range m) (fun i _ => (lamp_mem (fun u => u<m) i).2)).trans_eq
    (by simp)

theorem repite (j k : ℕ) (hj : j≤k) :
    ∑ u ∈ range (2^k), Listas.indica 1 s j u = 2^k*Listas.mu 1 s j := by
  have he (n u : ℕ) : Listas.indica 1 s j (2^j*n+u) = Listas.indica 1 s j u := by
    unfold Listas.indica
    rw [show walk j (2^j*n+u) = walk j u by exact funext (periodo j u n)]
  conv_lhs => rw [show (2:ℕ)^k = 2^j*2^(k-j) by rw [←pow_add,Nat.add_sub_of_le hj]]
  rw [acumular _ _ _ he,Listas.mu,TresPistas.media,
    show (2:ℝ)^k=2^j*2^(k-j) by rw [←pow_add,Nat.add_sub_of_le hj]]
  push_cast
  field_simp

theorem muchos (hf : After m F) (hj : j≤k+1) :
    acum (luz (cambia F)) (2^(k+1)) ≤ m*(2:ℝ)^j+2^(k+1)*Listas.mu 1 (paleta k) j := by
  have he := sum_le_sum (s:=range (2^(k+1))) fun _ h => prueba hf (mem_range.mp h) j
  rw [sum_add_distrib,repite _ _ hj] at he
  refine he.trans (add_le_add ?_ le_rfl)
  exact (umbral _ _).trans_eq (by push_cast; rfl)

end
#print axioms crece_tam
#print axioms paleta_mono
#print axioms prueba
#print axioms repite
#print axioms muchos
end CapasAltas
