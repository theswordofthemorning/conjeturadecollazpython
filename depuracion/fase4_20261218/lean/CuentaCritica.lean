import VisitasBreves
import RelojesCriticos
import PerdidaInicial

/- Resultado uniforme en los destinos, en función de X. La primera
   visita cuenta pasos de Siracusa y no tiene tope de duración. -/
namespace Visitas
open Salidas Reinicios PrimeraAfin FranjaCritica Real Finset
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024

def Escasa (X : ℝ) (a : Finset ℕ) (x : ℕ) : Prop :=
  x%2=1 ∧ ∃ y∈a, y%2=1 ∧ ∃ r, primera y r x ∧
    (cuenta r x:ℝ) ≤ delta*r + logb 2 X/200

def casos (X : ℕ) (a : Finset ℕ) := (Icc 1 X).filter (Escasa X a)

def factor : ℝ := limite + 2 + 2^600

theorem factor_pos : 0<factor := by
  have := limite_nn
  unfold factor
  positivity

variable {m x X : ℕ} {a s : Finset ℕ}

theorem pronto_o_excepcion (l : x≤2^m) (v : Escasa X a x) (h : logb 2 X ≤ (m:ℝ))
    (r : Regular m x) (t : 300000≤m) :
    ∃ y∈a, ∃ j, 2*j<m ∧ iterar j x=y := by
  obtain ⟨o,y,p,b,k,i,g⟩ := v
  obtain ⟨j,z,e,u,w⟩ := traduce_reloj o b i
  refine ⟨y,p,j,?_,e⟩
  by_contra! d
  have q := impar_inicial (by omega) z l r d t o (by rwa [e])
  rw [u,w] at q
  linarith only [g,h,q]

theorem por_bits (l : X≤2^m) (h : logb 2 X ≤ (m:ℝ))
    (n : (#a:ℝ) ≤ (2:ℝ)^(exDestinos*m)) :
    (#(casos X a):ℝ) ≤ factor * techo m := by
  have f := limite_nn
  have y := techo_pos m
  rcases Nat.le_total m 300000 with e|e
  · have u : casos X a ⊆ Icc 1 X := filter_subset _ _
    have c := card_le_card u
    rw [Nat.card_Icc] at c
    have w : (#(casos X a):ℝ) ≤ (2:ℝ)^m :=
      by exact_mod_cast (show #(casos X a) ≤ 2^m by omega)
    apply (w.trans (pequeno e)).trans
    apply mul_le_mul_of_nonneg_right _ y.le
    unfold factor
    linarith
  · let B := casos X a
    have k (x : ℕ) (hx : x∈B) : 1≤x ∧ x≤X :=
      mem_Icc.mp (mem_filter.mp hx).1
    have b := temprana (B.filter (Regular m)) a n (by
      intro x hx
      obtain ⟨u,r⟩ := mem_filter.mp hx
      exact pronto_o_excepcion ((k x u).2.trans l) (mem_filter.mp u).2 h r e)
    have c := ahorro (B.filter (fun i => ¬Regular m i)) (m:=m) (u:=1) (by
      intro i hi
      have z := k _ (mem_filter.mp hi).1
      exact ⟨z.1,by omega⟩) (fun i hi => (mem_filter.mp hi).2)
    have d := add_le_add b c
    rw [←Nat.cast_add,card_filter_add_card_filter_not] at d
    apply d.trans
    unfold factor
    linarith only [show 0 ≤ (2:ℝ)^600 * techo m by positivity]

theorem para_todo_X (e : 0<X) (n : (#a:ℝ) ≤ (X:ℝ)^exDestinos) :
    (#(casos X a):ℝ) ≤ (factor*2)*(X:ℝ)^exponente := by
  let m := ⌈logb 2 (X:ℝ)⌉₊
  have w : 0<(X:ℝ) := by exact_mod_cast e
  have g : (1:ℝ)≤X := by exact_mod_cast e
  have z := Real.logb_nonneg (by norm_num : (1:ℝ)<2) g
  have h : logb 2 X ≤ m := Nat.le_ceil _
  have u : (m:ℝ)< logb 2 X+1 := Nat.ceil_lt_add_one z
  have l : (X:ℝ)≤2^m := by
    have v := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) h
    rwa [rpow_logb (by norm_num) (by norm_num) w,rpow_natCast] at v
  have t : (#a:ℝ) ≤ (2:ℝ)^(exDestinos*m) := by
    rw [mul_comm,rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
    exact n.trans (rpow_le_rpow w.le l (by norm_num [exDestinos]))
  apply (por_bits (by exact_mod_cast l) h t).trans
  have y : techo m ≤ 2*(X:ℝ)^exponente := by
    have p : exponente*m ≤ 1 + logb 2 X*exponente := by
      unfold exponente
      linarith only [u]
    have b := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) p
    rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_one,
        rpow_mul (by norm_num : (0:ℝ)≤2) (logb 2 X),
        rpow_logb (by norm_num) (by norm_num) w] at b
    exact b
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left y factor_pos.le

theorem uniforme :
    ∃ K : ℝ, 0<K ∧ ∀ (X : ℕ), 0<X → ∀ a : Finset ℕ, (#a:ℝ)≤(X:ℝ)^((249:ℝ)/500) →
      (#(casos X a):ℝ)≤K*(X:ℝ)^((499:ℝ)/500) :=
  ⟨factor*2,mul_pos factor_pos (by norm_num),fun _ h _ l => para_todo_X h l⟩

theorem un_destino :
    ∃ K : ℝ, 0<K ∧ ∀ (X y : ℕ), 0<X → y%2=1 →
      (#((Icc 1 X).filter (fun x => x%2=1 ∧ ∃ r, primera y r x ∧
        (cuenta r x:ℝ) ≤ (2-logb 2 3)*r + logb 2 X/200)):ℝ) ≤ K*(X:ℝ)^((499:ℝ)/500) := by
  obtain ⟨K,h,k⟩ := uniforme
  refine ⟨K,h,fun X y e u => ?_⟩
  have l : (#({y} : Finset ℕ):ℝ) ≤ (X:ℝ)^((249:ℝ)/500) := by
    rw [card_singleton,Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast e) (by norm_num)
  apply le_trans _ (k X e {y} l)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨v,g,p⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨v,g,y,mem_singleton_self _,u,p⟩

end
end Visitas

#print axioms Visitas.por_bits
#print axioms Visitas.para_todo_X
#print axioms Visitas.uniforme
#print axioms Visitas.un_destino
