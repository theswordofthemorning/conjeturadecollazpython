import PrecioCapas
import TodasLasMarcas

/-!
  Un punto arbitrario en cada bloque consecutivo de M. Se compara
  el voto elegido con TODOS los votos del bloque precedente.
-/
namespace Seleccion
open Finset Filter Topology CollatzLocal CollatzLocal.Power CollatzLocal.Narrow.TailDensity
open CollatzLocal.Descent Auditoria Auditoria.Arbol TresPistas
open scoped Classical
noncomputable section
local notation "ℓ" => Ritmo.rango
variable {M N k C x y a b d : ℕ} {U V F : ℕ → Prop} {p : ℝ} {r : ℕ → ℕ}

def bits (M : ℕ) := ℓ M + 2

def Salta (C : ℕ) (U V : ℕ → Prop) :=
  ∀ x y k : ℕ, 2^(C*k) ≤ x → x ≤ y → y ≤ 3*x →
    juntas k x (0,0) (0,y-x) → U x → V y

def muestra (M : ℕ) (r : ℕ → ℕ) (V : ℕ → Prop) (i : ℕ) := V (M*i+r i)

def falla (M k : ℕ) := Listas.indica 1 (Listas.abanico (bits M)) k

theorem por_bloques (M N : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range (M*N), f x) = ∑ i ∈ range N, ∑ j ∈ range M, f (M*i+j) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

theorem adelante (V : ℕ → Prop) (N : ℕ) :
    (∑ i ∈ range N, luz V (i+1)) ≤ (∑ i ∈ range N, luz V i)+1 := by
  have e := sum_range_succ (luz V) N
  rw [sum_range_succ'] at e
  have h : 0≤luz V 0 := (lamp_mem V 0).1
  have h' : luz V N≤1 := (lamp_mem V N).2
  linarith only [e,h,h']

theorem fallas (k X : ℕ) (h : 2^k ≤ X) :
    (∑ x ∈ range X, falla M k x) ≤ 2*X*Listas.mu 1 (Listas.abanico (bits M)) k := by
  let n := X/2^k+1
  have hu : X ≤ 2^k*n := by
    exact (Nat.lt_mul_div_succ X (by positivity : 0<2^k)).le
  have hx : 2^k*n ≤ 2*X := by
    unfold n
    rw [Nat.mul_succ]
    have := Nat.mul_div_le X (2^k)
    omega
  have hs (i j : ℕ) : falla M k (2^k*i+j)=falla M k j := by
    unfold falla Listas.indica
    rw [show Fuse.Linear.walk k (2^k*i+j) = Fuse.Linear.walk k j by exact funext (periodo k j i)]
  have hn : 0 ≤ ∑ x ∈ range (2^k), falla M k x :=
    sum_nonneg (fun _ _ => by unfold falla Listas.indica;split <;> norm_num)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hu)
    (fun _ _ _ => (show 0≤falla M k _ by unfold falla Listas.indica;split <;> norm_num))).trans ?_
  rw [acumular _ _ _ hs]
  have hv : (2:ℝ)^k*n ≤ 2*X := by exact_mod_cast hx
  change (n:ℝ)*_ ≤ 2*X*((∑ x ∈ range (2^k), falla M k x)/(2:ℝ)^k)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hv hn]

theorem compara (h : Salta C U V) (hxy : x ≤ y) (hy : y < x+2*M) :
    luz U x ≤ luz V y+luz (fun i => i<M+2^(C*k)) x+falla M k x := by
  have ht : 2*M < 2^bits M := by
    unfold bits
    rw [show ℓ M+2=ℓ M+1+1 by omega,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1<2) _) (by decide)
  have he : U x → M+2^(C*k)≤x →
      ((Listas.abanico (bits M)).image (Fuse.Linear.walk k x)).card ≤ 1 → V y := by
    intro hu h1 h2
    apply h x y k (by omega) hxy (by linarith only [hy, (Nat.le_add_right _ _).trans h1]) _ hu
    exact card_le_one.mp h2 _
      (mem_image_of_mem _ (Listas.miembro.mpr ⟨Nat.zero_le _,by positivity⟩)) _
      (mem_image_of_mem _ (Listas.miembro.mpr ⟨Nat.zero_le _,by omega⟩))
  unfold luz falla Listas.indica
  split_ifs <;> norm_num1
  all_goals exfalso; apply ‹¬V y›; exact he (by assumption) (by omega) (by assumption)

end
#print axioms por_bloques
#print axioms adelante
#print axioms fallas
#print axioms compara
end Seleccion
