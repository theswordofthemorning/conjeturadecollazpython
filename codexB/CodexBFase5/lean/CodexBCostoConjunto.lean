import CodexBCostoDesfase

/- Codex B · Todos los relojes de una trayectoria por clase
   inyectiva se cuentan a la vez en la estimación de F4. -/
namespace CodexBCostoConjunto
open Salidas Finset
variable {S : ℕ → Prop} {s : Finset (ℕ × ℕ)} {x y i j b n : ℕ}

structure Separados (S : ℕ → Prop) : Prop where
  pos : ∀ ⦃x⦄, S x → 0<x
  distintos : ∀ ⦃x y i j⦄, S x → S y → iterar i x=iterar j y → x=y ∧ i=j

def sitio (z : ℕ × ℕ) := iterar z.2 z.1
def cubo (s : Finset (ℕ × ℕ)) (b : ℕ) :=
  s.filter (fun z=>32^b≤sitio z ∧ sitio z<32^(b+1))

theorem cuenta (p : Separados S) (g : ∀ z∈s, S z.1) (b : ℕ) :
    #(cubo s b) ≤ 2*29^(b+1) := by
  let k := 5*(b+1)
  have q : #(cubo s b) ≤ #(Regresos.imagen k k) := by
    apply card_le_card_of_injOn (fun z=>iterar k (sitio z))
    · intro z h
      obtain ⟨_,_,l⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨sitio z,mem_range.mpr (by unfold k;rw [pow_mul];exact l),rfl⟩
    rintro ⟨x,i⟩ f ⟨y,j⟩ h e
    change iterar k (iterar i x)=iterar k (iterar j y) at e
    rw [←sumar,←sumar] at e
    obtain ⟨a,t⟩ := p.distintos (g _ (mem_filter.mp f).1) (g _ (mem_filter.mp h).1) e
    change x=y at a
    rw [a,Nat.add_right_cancel t]
  have v := q.trans (CuentaTreinta.imagen (b+1))
  have w := Nat.pow_le_pow_left (show 27≤29 by decide) (b+1)
  omega

noncomputable def cargo (z : ℕ × ℕ) : ℝ := 1/(3*(sitio z:ℝ))

theorem una (p : Separados S) (g : ∀ z∈s, S z.1) (b : ℕ) :
    (∑ z∈cubo s b, cargo z) ≤ (58/3)*(29/32:ℝ)^b := by
  have h : (#(cubo s b):ℝ)≤2*29^(b+1) := by exact_mod_cast cuenta p g b
  calc
    _ ≤ ∑ _z∈cubo s b, 1/(3*32^b:ℝ) := by
      apply sum_le_sum
      intro z f
      unfold cargo
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast (mem_filter.mp f).2.1 : (32:ℝ)^b≤sitio z) (by norm_num)
    _ = (#(cubo s b):ℝ)*(1/(3*32^b)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 2*29^(b+1)*(1/(3*32^b:ℝ)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [div_pow,pow_succ];ring

def altos (s : Finset (ℕ × ℕ)) (b : ℕ) := s.filter (fun z=>32^b≤sitio z)

theorem altas (p : Separados S) (g : ∀ z∈s, S z.1) (b n : ℕ)
    (fin : ∀ z∈s, sitio z<32^(b+n)) :
    (∑ z∈altos s b, cargo z) ≤ (1856/9)*(29/32:ℝ)^b := by
  induction n generalizing b with
  | zero =>
    have t : altos s b=∅ := by
      rw [eq_empty_iff_forall_notMem]
      exact fun z h=>(fin z (mem_filter.mp h).1).not_ge (mem_filter.mp h).2
    rw [t,sum_empty]
    positivity
  | succ n ih =>
    have h : altos s b=cubo s b ∪ altos s (b+1) := by
      ext z
      have v : 32^b≤32^(b+1) := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [altos,cubo,mem_union,mem_filter]
      by_cases f : z∈s <;> simp only [f,true_and,false_and,false_or]
      omega
    have d : Disjoint (cubo s b) (altos s (b+1)) := by
      rw [disjoint_left]
      exact fun _ a c=>(mem_filter.mp a).2.2.not_ge (mem_filter.mp c).2
    rw [h,sum_union d]
    apply le_trans (add_le_add (una p g b) (ih (b+1) (by rwa [show b+1+n=b+(n+1) by omega])))
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem total (p : Separados S) (g : ∀ z∈s, S z.1) (b : ℕ) (l : ∀ z∈s, 32^b≤sitio z) :
    (∑ z∈s, cargo z) ≤ (1856/9)*(29/32:ℝ)^b := by
  have t : altos s b=s := filter_true_of_mem l
  let N := ∑ z∈s, sitio z
  rw [←t]
  apply altas p g b N
  intro z v
  have a : sitio z≤N := single_le_sum (f:=sitio) (fun _ _=>Nat.zero_le _) v
  exact (a.trans_lt Nat.lt_two_pow_self).trans_le
    ((Nat.pow_le_pow_left (by decide : 2≤32) N).trans (Nat.pow_le_pow_right (by decide) (by omega)))

end CodexBCostoConjunto

#print axioms CodexBCostoConjunto.cuenta
#print axioms CodexBCostoConjunto.una
#print axioms CodexBCostoConjunto.total
