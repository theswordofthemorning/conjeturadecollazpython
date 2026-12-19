import ReunionFutura

/-!
  Versión con fechas individuales y restricciones por conjunto
  de fondos. Se puede usar toda la muestra natural, la banda de
  Banthia o los índices de una progresión.
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000
open Longitud Power
variable {L : ℕ}
local notation "ℓ" => Ritmo.rango

theorem inferior (y T : ℕ) : minimo y≤observed y T := by
  obtain ⟨i,_,hi⟩ := mem_image.mp (min'_mem ((range (T+1)).image fun j => collatz^[j] y)
    ⟨y,mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩⟩)
  exact (baja _ _).trans_eq hi

theorem individual (S : Finset ℕ) (y T : ℕ) :
    (∑ b∈S,if minimo y=b then b else 0) ≤ observed y T := by
  refine le_trans ?_ (inferior y T)
  by_cases h : minimo y∈S
  · rw [sum_eq_single_of_mem (minimo y) h,ite_eq_left rfl]
    exact fun _ _ hv => ite_eq_right (Ne.symm hv)
  exact (sum_eq_zero (fun b hb => ite_eq_right (show minimo y ≠ b from
    fun he => h (he.symm ▸ hb)))).trans_le (Nat.zero_le _)

theorem cuenta (S U : Finset ℕ) (x V : ℕ → ℕ)
    (h : ∀ b∈S, N≤K*b*#{i∈U | minimo (x i)=b}) :
    N*S.card≤K*∑ i∈U, observed (x i) (V i) := by
  calc
    _ = ∑ _b∈S,N := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ b∈S,K*(∑ i∈U,if minimo (x i)=b then b else 0) := by
      apply sum_le_sum
      intro b hb
      rw [←sum_filter,sum_const,smul_eq_mul,Nat.mul_comm _ b,←Nat.mul_assoc]
      exact h b hb
    _ ≤ _ := by
      rw [←mul_sum,sum_comm]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun i _ => individual S (x i) (V i))

theorem banda (datos : Datos) (hb : Bottom b) (hn : inicio b≤N) :
    N≤precio b*#{i∈band N | minimo i=b} := by
  refine (datos.fondo hb hn).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  exact fun _ h => mem_filter.mpr ⟨(marca h).1,desde_fondo h⟩

theorem completa (datos : Datos) (hb : Bottom b) (hn : inicio b≤N) :
    N≤precio b*#{i∈range N | minimo i=b} := by
  refine (banda datos hb hn).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (mem_band.mp hi).2.1,hg⟩

theorem progresion (datos : Datos) (hb : Bottom b) (hn : inicio b≤N)
    (hs : Hasta (ℓ (b+1)+2) (precio b) N M a) :
    N≤2*precio b*#{i∈range N | minimo (M*i+a)=b} := by
  have h := efectivo (transferencia (estable b)) (by omega)
    (Nat.mul_pos (Nat.two_pow_pos 424738) hb.1.pos : 1≤precio b) hs
  have he := h (by
    intro X hx
    have hh := completa datos hb (hn.trans hx)
    convert! hh using 1
    congr 2
    ext i
    simp)
  convert! he using 1
  unfold cantidadAP
  congr 2
  ext i
  simp

#print axioms inferior
#print axioms cuenta
#print axioms banda
#print axioms completa
#print axioms progresion
end
end Futuro
