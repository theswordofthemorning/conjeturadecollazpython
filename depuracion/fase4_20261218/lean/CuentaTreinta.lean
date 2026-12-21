import PalabrasBarrera
import PrimeraAfin

/- Una compresión más gruesa que la asintótica de Regresos.
   Las constantes permiten usar el resultado sin una tabla. -/
namespace CuentaTreinta
open Finset Salidas Reinicios Cota PrimeraAfin
variable {k n d x i j : ℕ}

def carga (k x : ℕ) := 3^peso k x * 2^(k-peso k x)

theorem paso (k x : ℕ) : carga (k+1) x = (2+x%2)*carga k (T x) := by
  have e := tope k (T x)
  unfold carga
  rw [peso]
  rcases show x%2=0 ∨ x%2=1 by omega with v|v
  · rw [v,zero_add,show k+1-peso k (T x)=k-peso k (T x)+1 by omega,pow_succ]
    ring
  · rw [v,show k+1-(1+peso k (T x))=k-peso k (T x) by omega,pow_add]
    ring

theorem media (k a b : ℕ) (hb : b%2=1) :
    (∑ i∈range (2^k), carga k (a+b*i))=5^k := by
  induction k generalizing a b with
  | zero => simp [carga,peso]
  | succ k ih =>
    rw [pow_succ',Regresos.partir]
    have rama (e : ℕ) :
        (∑ i∈range (2^k), carga (k+1) (a+b*(2*i+e)))=(2+(a+b*e)%2)*5^k := by
      let c := 3^((a+b*e)%2)*b
      have hc : c%2=1 := by unfold c;rw [Nat.mul_mod,hb];norm_num [Nat.pow_mod]
      rw [←ih (T (a+b*e)) c hc,mul_sum]
      apply sum_congr rfl
      intro i _
      obtain ⟨hp,ht⟩ := bit (a+b*e) 0 (b*i)
      simp only [pow_zero,one_mul] at hp ht
      have hs : a+b*(2*i+e)=a+b*e+2*(b*i) := by ring
      unfold c
      rw [hs,paso,hp,ht,←mul_assoc (3^_)]
    rw [rama 0,rama 1,pow_succ]
    simp only [mul_zero,add_zero,mul_one]
    rw [←add_mul,show 2+a%2+(2+(a+b)%2)=5 by omega,mul_comm]

theorem grande (u : 3*n ≤ peso (5*n) x) :
    108^n ≤ carga (5*n) x := by
  let w := peso (5*n) x
  have h : w ≤ 5*n := tope _ _
  have v : 2^(w-3*n) ≤ 3^(w-3*n) := Nat.pow_le_pow_left (by decide) _
  change _ ≤ 3^w * 2^(5*n-w)
  have t : 108^n=3^(3*n)*2^(2*n) := by
    rw [pow_mul,pow_mul,←mul_pow]
    norm_num
  rw [t,show 2*n=(w-3*n)+(5*n-w) by omega,pow_add,←mul_assoc]
  apply Nat.mul_le_mul_right
  apply le_trans (Nat.mul_le_mul_left _ v)
  rw [←pow_add,show 3*n+(w-3*n)=w by omega]

def muchos (n : ℕ) := (range (32^n)).filter (fun a => 3*n<peso (5*n) a)

theorem cuantos (n : ℕ) : #(muchos n) ≤ 29^n := by
  have h : (∑ a∈muchos n, 108^n) ≤ ∑ a∈muchos n, carga (5*n) a := by
    exact sum_le_sum (fun a ha => grande (mem_filter.mp ha).2.le)
  have q := h.trans (sum_le_sum_of_subset (filter_subset _ _))
  have z : (∑ a∈range (32^n), carga (5*n) a)=5^(5*n) := by
    have g := media (5*n) 0 1 rfl
    simpa [pow_mul] using g
  rw [z,sum_const,nsmul_eq_mul] at q
  apply Nat.le_of_mul_le_mul_right (q.trans _) (show 0<108^n by positivity)
  rw [←mul_pow,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem imagen (n : ℕ) : #(Regresos.imagen (5*n) (5*n)) ≤ 27^n+29^n := by
  let t := (muchos n).image (iterar (5*n))
  have h : Regresos.imagen (5*n) (5*n) ⊆ range (27^n) ∪ t := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    rw [mem_range] at hx
    apply mem_union.mpr
    rcases Nat.lt_or_ge (3*n) (peso (5*n) x) with u|u
    · exact Or.inr (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr (by simpa [pow_mul] using hx),u⟩,rfl⟩)
    · apply Or.inl
      apply mem_range.mpr
      have g := Precision.porDebajo _ _ 1 (by rw [mul_one]; exact hx)
      rw [mul_one] at g
      apply lt_of_lt_of_le g
      rw [show 27^n=3^(3*n) by rw [pow_mul];norm_num]
      exact Nat.pow_le_pow_right (by decide) u
  have u : #t ≤ 29^n := card_image_le.trans (cuantos n)
  have g := (card_le_card h).trans (card_union_le _ _)
  rw [card_range] at g
  omega

theorem separa (p : Inicial d x) (h : i<j) (z : j≤d) :
    iterar i x ≠ iterar j x := by
  intro e
  apply p (i+(d-j)) (by omega)
  rw [Salidas.sumar,e,←Salidas.sumar,show j+(d-j)=d by omega]

theorem distintas (p : Inicial d x) (u : i≤d) (v : j≤d)
    (e : iterar i x=iterar j x) : i=j := by
  rcases lt_trichotomy i j with g|g|g
  · exact False.elim (separa p g v e)
  · exact g
  · exact False.elim (separa p g u e.symm)

def indices (d x n : ℕ) := (range d).filter (fun i => iterar i x<32^n)

theorem altura (p : Inicial d x) (n : ℕ) : #(indices d x n) ≤ 3*29^n := by
  let s := (range (d-5*n)).filter (fun i => iterar i x<32^n)
  have h : #s ≤ #(Regresos.imagen (5*n) (5*n)) := by
    apply card_le_card_of_injOn (fun i => iterar (i+5*n) x)
    · intro i hi
      have h := (mem_filter.mp hi).2
      exact mem_image.mpr ⟨iterar i x,mem_range.mpr (by simpa [pow_mul] using h),
          (Salidas.sumar _ _ _).symm⟩
    · intro i hi j hj e
      have a := mem_range.mp (mem_filter.mp hi).1
      have b := mem_range.mp (mem_filter.mp hj).1
      exact Nat.add_right_cancel (distintas p (by omega) (by omega) e)
  have u : indices d x n ⊆ s ∪ Ico (d-5*n) d := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    rw [mem_range] at a
    apply mem_union.mpr
    rcases Nat.lt_or_ge i (d-5*n) with v|v
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr v,b⟩)
    · exact Or.inr (mem_Ico.mpr ⟨v,a⟩)
  have q := (card_le_card u).trans (card_union_le _ _)
  rw [Nat.card_Ico] at q
  have a := Nat.pow_le_pow_left (show 27≤29 by decide) n
  have b : 5*n+1≤29^n := by
    clear a q u h s
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have g := imagen n
  omega

end CuentaTreinta
#print axioms CuentaTreinta.media
#print axioms CuentaTreinta.altura
