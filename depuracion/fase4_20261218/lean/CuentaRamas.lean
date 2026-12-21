import CitasProporcionales

/- Cota de unión sobre palabras inversas, con un único parámetro de
   la progresión y sin hipótesis de independencia de las distintas ramas. -/
namespace CuentaRamas
open Finset Salidas Reinicios Cota
open scoped Classical
variable {y x a s t N D p q c b i J r : ℕ}

def Vale (J p q y : ℕ) : Prop :=
  ∃ d≤J, ∃ x, iterar d x=y ∧ p*2^d≤q*3^peso d x

noncomputable def lista (N : ℕ) (P : ℕ → Prop) := (range N).filter P

noncomputable def casos (N : ℕ) (P : ℕ → Prop) := #(lista N P)

variable {A B C : ℕ → Prop}

theorem topeN (N : ℕ) (A : ℕ → Prop) : casos N A ≤ N := by
  simpa [casos,lista] using (card_filter_le (range N) A)

theorem union (h : ∀ t<N, A t → B t ∨ C t) :
    casos N A ≤ casos N B + casos N C := by
  apply le_trans _ (card_union_le (lista N B) (lista N C))
  apply card_le_card
  intro t ht
  simp only [lista,mem_filter,mem_range,mem_union] at ht ⊢
  exact (h t ht.1 ht.2).imp (And.intro ht.1) (And.intro ht.1)

theorem incluir (h : ∀ t<N, A t → B t) : casos N A ≤ casos N B := by
  apply card_le_card
  intro t ht
  simp only [lista,mem_filter,mem_range] at ht ⊢
  exact ⟨ht.1,h t ht.1 ht.2⟩

theorem ninguna (h : ∀ t<N, ¬ A t) : casos N A=0 := by
  rw [casos,card_eq_zero,eq_empty_iff_forall_notMem]
  intro t ht
  simp only [lista,mem_filter,mem_range] at ht
  exact h _ ht.1 ht.2

theorem separa (h : Vale (J+1) p q y) (a : q<p) :
    Vale J (2*p) q (2*y) ∨
    (y%3=2 ∧ Vale J (2*p) (3*q) ((2*y-1)/3)) := by
  obtain ⟨d,hd,x,rfl,g⟩ := h
  cases d with
  | zero => simp [peso] at g; omega
  | succ d =>
    rw [Salidas.sumar,iterar,iterar]
    rw [sumaPeso,peso,peso,add_zero,pow_add 3,pow_succ 2] at g
    have b : d≤J := by omega
    by_cases e : iterar d x%2=0
    · left
      have z : iterar d x=2*T (iterar d x) := by rw [T,ite_eq_left e];omega
      rw [e,pow_zero,mul_one] at g
      exact ⟨d,b,x,z,by linarith only [g]⟩
    · right
      have z : 2*T (iterar d x)=3*iterar d x+1 := by rw [T,ite_eq_right e]; omega
      rw [show iterar d x%2=1 by omega,pow_one] at g
      exact ⟨by omega,d,b,x,by omega,by linarith only [g]⟩

theorem cifra (a : ℕ) (h : s%3≠0) :
    ∃ i<3, (a+s*i)%3=2 ∧ ∀ t, (a+s*t)%3=2 → t%3=i := by
  have m : ∀ t, (a+s*t)%3=(a%3+s%3*(t%3))%3 := by
    intro t
    rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod_mod]
  rcases show s%3=1 ∨ s%3=2 by omega with e|e <;>
    rcases show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega with u|u|u
  all_goals
    simp only [m,e,u]
    first
    | exact ⟨0,by decide,by decide,by intro;omega⟩
    | exact ⟨1,by decide,by decide,by intro;omega⟩
    | exact ⟨2,by decide,by decide,by intro;omega⟩

theorem un_tercio (h : s%3≠0) (a p q N J : ℕ) :
    ∃ b, casos (3*N) (fun t => (a+s*t)%3=2 ∧ Vale J p q ((2*(a+s*t)-1)/3)) ≤
         casos N (fun t => Vale J p q (b+2*s*t)) := by
  obtain ⟨i,_,e,d⟩ := cifra a h
  refine ⟨(2*(a+s*i)-1)/3,?_⟩
  apply card_le_card_of_injOn (fun t => t/3)
  · intro t ht
    simp only [mem_coe,lista,mem_filter,mem_range] at ht ⊢
    have u : t=i+3*(t/3) := by have := d _ ht.2.1;omega
    have z : (2*(a+s*t)-1)/3=(2*(a+s*i)-1)/3+2*s*(t/3) := by
      have f : a+s*t=a+s*i+3*(s*(t/3)) := by
        calc
          _ = a+s*(i+3*(t/3)) := congrArg (fun k => a+s*k) u
          _ = _ := by ring
      rw [mul_assoc 2 s]
      omega
    exact ⟨by omega,z ▸ ht.2.2⟩
  · intro t ht v hv eq
    simp only [mem_coe,lista,mem_filter,mem_range] at ht hv
    have j := d _ ht.2.1
    have k := d _ hv.2.1
    change t/3=v/3 at eq
    omega


theorem cuenta (p q J a N : ℕ) (hs : s%3≠0) (hn : 3^J ∣ N) :
    p^2*casos N (fun t => Vale J p q (a+s*t)) ≤ q^2*N := by
  induction J generalizing p q a s N with
  | zero =>
    by_cases b : p ≤ q
    · exact Nat.mul_le_mul (Nat.pow_le_pow_left b _) (topeN _ _)
    · have e : casos N (fun t => Vale 0 p q (a+s*t))=0 := by
        apply ninguna
        rintro t _ ⟨d,h,x,_,g⟩
        simp only [show d=0 by omega,peso,pow_zero,mul_one] at g
        exact b g
      rw [e,mul_zero];omega
  | succ J ih =>
    by_cases b : p ≤ q
    · exact Nat.mul_le_mul (Nat.pow_le_pow_left b _) (topeN _ _)
    obtain ⟨n,h⟩ : ∃ n,N=3*n ∧ 3^J ∣ n := by
      obtain ⟨u,rfl⟩ := hn
      exact ⟨3^J*u,by ring, u,rfl⟩
    obtain ⟨rfl,hdiv⟩ := h
    have d : (2*s)%3≠0 := by omega
    have ha := ih (2*p) q (2*a) (3*n) d (dvd_mul_of_dvd_right hdiv _)
    obtain ⟨z,hz⟩ := un_tercio hs a (2*p) (3*q) n J
    have hb := ih (2*p) (3*q) z n d hdiv
    have u : casos (3*n) (fun t => Vale (J+1) p q (a+s*t)) ≤
        casos (3*n) (fun t => Vale J (2*p) q (2*a+2*s*t)) +
        casos n (fun t => Vale J (2*p) (3*q) (z+2*s*t)) := by
      apply le_trans _ (Nat.add_le_add_left hz _)
      apply union
      intro t ht he
      have g := separa he (by omega)
      rw [mul_assoc 2 s t,←mul_add 2 a]
      exact g
    have v := Nat.mul_le_mul_left (p^2) u
    linarith only [ha,hb,v]

theorem potencia_dos (k : ℕ) : (2^k)%3≠0 := by
  induction k with
  | zero => decide
  | succ k _ => rw [pow_succ]; omega

end CuentaRamas
#print axioms CuentaRamas.cuenta
