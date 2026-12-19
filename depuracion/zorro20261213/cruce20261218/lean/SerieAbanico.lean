import Abanico

/-!
  El tamaño del conjunto se adapta a la escala del número de bits.
  Las potencias elegidas dejan una serie geométrica por banda.
-/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}
variable {h : ℕ}

def escala (k : ℕ) := Nat.log 2 k / 10000
def tam (k : ℕ) : ℕ := 2^escala k
def formas (k : ℕ) := abanico (tam k)
def lado (h : ℕ) : ℕ := 2^(10000*h)

theorem identifica (hk : k ∈ Ico (lado h) (lado (h+1))) : escala k = h := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  have hp : 0 < k := lt_of_lt_of_le (by unfold lado; positivity) hl
  have h1 : 10000*h ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) hl
  have h2 : Nat.log 2 k < 10000*(h+1) := Nat.log_lt_of_lt_pow hp.ne' hu
  unfold escala
  omega

theorem inferior (k : ℕ) (hk : 0<k) : lado (escala k) ≤ k :=
  (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le (Nat.log 2 k) 10000)).trans
    (Nat.pow_log_le_self 2 hk.ne')

theorem superior (k : ℕ) : k < lado (escala k + 1) := by
  refine (Nat.lt_pow_succ_log_self (by decide : 1<2) k).trans_le
    (Nat.pow_le_pow_right (by decide) ?_)
  unfold escala
  omega

theorem deja (hh : 1≤h) (hl : lado h ≤ 2*k) :
    ∃ j, k=256*2^h+j ∧ 2^(10000*h)≤4*j ∧ 2^(9000*h) ≤ j := by
  have h1 : 256*2^h ≤ 2^(10000*h-2) := by
    rw [show 256=2^8 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2^(9000*h) ≤ 2^(10000*h-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : lado h = 4*2^(10000*h-2) := by
    unfold lado
    rw [show 4=2^2 by decide,←pow_add,Nat.add_sub_of_le (by omega)]
  exact ⟨k-256*2^h,by omega,by change lado h ≤ _; omega,by omega⟩

theorem decae (hh : 20≤h) : 10000*h+h ≤ 4*2^h := by
  induction h,hh using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem temprana (hh : 20≤h) (hk : lado h ≤ 2*k) :
    mu 2 (abanico (2^h)) k ≤ (1+4*K2)/((2:ℝ)^(10000*h)*2^h) := by
  obtain ⟨j,rfl,h1,h2⟩ := deja (by omega : 1≤h) hk
  have ha : ((2:ℝ)^(9*h))^1000 ≤ (1:ℝ)+j := by
    rw [←pow_mul,show 9*h*1000=9000*h by omega]
    exact (show (2:ℝ)^(9000*h) ≤ j by exact_mod_cast h2).trans (by linarith)
  refine (comprimidas (Nat.one_le_pow _ _ (by decide)) (by positivity) ha).trans ?_
  rw [add_div]
  apply add_le_add
  · rw [one_div,inv_pow,←one_div,←pow_add,show (16:ℝ)=2^4 by norm_num,←pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (decae hh))
  · have hc : (2:ℝ)^(10000*h) ≤ 4*(1+(j:ℝ)) := by
      have hd : (2:ℝ)^(10000*h) ≤ 4*j := by exact_mod_cast h1
      linarith
    rw [Nat.cast_pow,Nat.cast_ofNat,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show 9*h=8*h+h by omega,pow_add,Nat.mul_comm 8 h,pow_mul (2:ℝ) h 8]
    have hv := mul_le_mul_of_nonneg_left hc (show 0 ≤ K2*(2^h)^8*2^h from
      mul_nonneg (mul_nonneg K2pos.le (by positivity)) (by positivity))
    linarith only [hv]

theorem acotada (hh : 20≤h) (hk : k ∈ Ico (lado h) (lado (h+1))) :
    mu 2 (formas k) k ≤ (1+4*K2)/((2:ℝ)^(10000*h)*2^h) := by
  rw [formas,tam,identifica hk]
  exact temprana hh (by have := (mem_Ico.mp hk).1; omega)

def lote : ℝ := 2^10000*(1+4*K2)

theorem lote_pos : 0 < lote := by have := K2pos; unfold lote; positivity

theorem por_banda (hh : 20≤h) :
    ∑ k ∈ Ico (lado h) (lado (h+1)), mu 2 (formas k) k ≤ lote*(1/2)^h := by
  refine (sum_le_sum (fun k hk => acotada hh hk)).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le (lado (h+1)) (lado h))
  have hv := K2pos
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  rw [lado,Nat.cast_pow,Nat.cast_ofNat,Nat.mul_succ,pow_add,lote,div_pow,one_pow]
  have ef (x y z a : ℝ) (hx : 0<x) :
      x*y*(a/(x*z))=y*a*(1/z) := by
    rw [div_mul_eq_div_div,←mul_div_assoc,←mul_div_assoc,mul_one_div]
    field_simp
  exact ef _ _ _ _ (by positivity)

end
#print axioms identifica
#print axioms deja
#print axioms decae
#print axioms temprana
#print axioms acotada
#print axioms por_banda
end Listas

