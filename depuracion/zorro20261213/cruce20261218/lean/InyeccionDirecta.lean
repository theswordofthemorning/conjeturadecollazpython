import PrefijoRapido

/-!
  Cada padre recibe una copia entera de la banda. El tiempo de unión
  es común dentro del padre. No se divide por el número de fechas ni
  se pierde un factor de dos al redondear la longitud.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime Salidas Reinicios
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {K : ℕ}
set_option exponentiation.threshold 2048
open Longitud
open Power Pace Rival Slide Descent Raices Five
local notation "clk" => CollatzLocal.Power.clock
variable {α β : ℝ}
variable {X L : ℕ}

theorem impar (h : Odd y) : y≤tmap y ∧ tmap y≤2*y ∧ ¬3 ∣ tmap y ∧
    2*tmap y=3*y+1 := by
  have ho := Nat.odd_iff.mp h
  rw [tmap,ite_eq_right (by omega)]
  omega

theorem llevar (h : Cabe M r d K) (hy : Odd y) (hy' : 1<y) (hc : Banda.Cumple y) :
    ∃ i, i≤2^K*y ∧ tmap^[d] (M*i+r)=tmap y ∧ Banda.Cumple (M*i+r) := by
  obtain ⟨h1,h2,h3,_⟩ := impar hy
  obtain ⟨i,hi,he,b,hb,hf⟩ := h (tmap y) (by omega) h3
  refine ⟨i,?_,he,mantiene hy' ((Nat.mul_le_mul_left _ h1).trans hf) he hb
    (by norm_num : (6:ℝ)≤10.42818) (by norm_num : (3:ℝ)≤3.47606) hc⟩
  have hh := hi.trans (Nat.mul_le_mul_left _ h2)
  rw [Nat.mul_left_comm] at hh
  omega

theorem inyectar {A : Finset ℕ} {F : ℕ → Prop} (h : Cabe M r d K)
    (hn : 2^K*(X-1)<N) (ha : ∀ y∈A, y<X ∧ Odd y)
    (hp : ∀ y∈A, ∀ x b, d≤2*b → 2^b*tmap y≤x → tmap^[d] x=tmap y → F x) :
    A.card ≤ cantidadAP F N M r := by
  have hs (y : ℕ) (hy : y∈A) :
      ∃ i, i<N ∧ tmap^[d] (M*i+r)=tmap y ∧ F (M*i+r) := by
    obtain ⟨hl,ho⟩ := ha y hy
    obtain ⟨h1,h2,h3,_⟩ := impar ho
    obtain ⟨i,hi,he,b,hb,hf⟩ := h (tmap y) (ho.pos.trans_le h1) h3
    refine ⟨i,?_,he,hp y hy _ _ hb hf he⟩
    have hh := hi.trans (Nat.mul_le_mul_left _ h2)
    rw [Nat.mul_left_comm] at hh
    have hx := (Nat.mul_le_mul_left _ (by omega : y≤X-1)).trans_lt hn
    omega
  choose! f hf using hs
  apply card_le_card_of_injOn f
  · exact fun y hy => mem_filter.mpr ⟨mem_range.mpr (hf y hy).1,(hf y hy).2.2⟩
  intro y hy z hz he
  change f y=f z at he
  have hh := (hf y hy).2.1
  rw [he,(hf z hz).2.1] at hh
  have h1 := (impar (ha y hy).2).2.2.2
  have h2 := (impar (ha z hz).2).2.2.2
  omega

theorem verter (h : Cabe M r d K) (hh : 512≤X) (hn : 2^K*(X-1)<N) :
    #(clockBand X) ≤ cantidadAP Banda.Cumple N M r := by
  rw [Banda.version]
  apply inyectar h hn
  · intro y hy
    obtain ⟨ha,_,ho,_⟩ := mem_filter.mp hy
    exact ⟨mem_range.mp ha,ho⟩
  intro y hy x b hd hf he
  obtain ⟨_,ha,ho,hc⟩ := mem_filter.mp hy
  exact mantiene (by omega : 1<y) ((Nat.mul_le_mul_left _ (impar ho).1).trans hf)
    he hd (by norm_num : (6:ℝ)≤10.42818) (by norm_num : (3:ℝ)≤3.47606) hc

theorem todoN (h : Cabe M r d K) (hl : 9≤L)
    (hL : ∀ X≥512, X≤2^L*#(clockBand X)) (N : ℕ) :
    N / 2^(K+L) ≤ cantidadAP Banda.Cumple N M r := by
  by_cases hn : N<2^(K+L)
  · rw [Nat.div_eq_of_lt hn]
    exact Nat.zero_le _
  rw [pow_add] at hn ⊢
  have h0 : 2^K*512 ≤ N :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl)).trans (le_of_not_gt hn)
  have hp := Nat.two_pow_pos K
  let X := (N-1)/2^K+1
  have hh : 2^K*(X-1)<N := by
    rw [show X-1=(N-1)/2^K by simp only [X,Nat.add_sub_cancel]]
    have ha := Nat.mul_div_le (N-1) (2^K)
    omega
  have hb : N≤2^K*X := by
    have ha := (Nat.div_lt_iff_lt_mul hp (y:=X) (x:=N-1)).mp (Nat.lt_succ_self _)
    rw [Nat.mul_comm X] at ha
    omega
  have hx := Nat.le_of_mul_le_mul_left (h0.trans hb) hp
  have hm := hb.trans (Nat.mul_le_mul_left _ ((hL X hx).trans
    (Nat.mul_le_mul_left _ (verter h hx hh))))
  rw [←Nat.mul_assoc] at hm
  exact Nat.div_le_of_le_mul hm

#print axioms todoN
#print axioms impar
#print axioms llevar
#print axioms inyectar
#print axioms verter
end
end Destino
