import AlturaInversa

/-!
  Deducimos la separación por la fecha común del árbol. El recuento
  de la unión adapta union_count de R. Banthia en Tree/Union.lean
  para un factor B que no tiene por qué ser una potencia de dos.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}
variable {θ : Prop} {l : BWord} {P : ℝ}

theorem separadas (h : Grupo F S u r e) (hs : ¬TPeriodic u) : Separated S := by
  intro x hx y hy z i j h1 h2
  have hu : tmap^[e+i] z=u := by
    rw [Function.iterate_add_apply,h1,trace_leads (h x hx).1.camino]
  have hv : tmap^[e+j] z=u := by
    rw [Function.iterate_add_apply,h2,trace_leads (h y hy).1.camino]
  have he := Nat.add_left_cancel (sin_retorno hs hu hv)
  subst j
  exact h1.symm.trans h2

theorem agrupar (hA : Separated S) (hL : 2^L ≤ S.card)
    (hu : ∀ x∈S, ∃ U : Finset ℕ, N≤2^(M+L)*B*U.card ∧
      (∀ n∈U, Meta θ B b N n) ∧ ∀ n∈U, ∃ j, tmap^[j] n=x) :
    ∃ A : Finset ℕ, (∀ n∈A, Meta θ B b N n) ∧ N ≤ 2^M*B*A.card := by
  choose! U hU using hu
  have hd : (S : Set ℕ).PairwiseDisjoint U := by
    intro x hx y hy hne
    refine disjoint_left.mpr fun z hzx hzy => hne ?_
    obtain ⟨i,hi⟩ := (hU x hx).2.2 z hzx
    obtain ⟨j,hj⟩ := (hU y hy).2.2 z hzy
    exact hA x hx y hy z i j hi hj
  refine ⟨S.biUnion U,?_,?_⟩
  · intro n hn
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hn
    exact (hU x hx).2.1 n h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos L)
  calc
    _ ≤ S.card * N := Nat.mul_le_mul_right N hL
    _ = ∑ _x ∈ S, N := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ x ∈ S, 2^(M+L)*B*(U x).card := sum_le_sum (fun x hx => (hU x hx).1)
    _ = 2^(M+L)*B*(S.biUnion U).card := by rw [← mul_sum,card_biUnion hd]
    _ = _ := by rw [pow_add];ring

theorem reune_hoja (ho : Odd b) (hb : b≤B)
    (hv : Banda u x r e (2^19000)) (hu : u≤2^K*B)
    (hd : ∀ t, Trace x t 9591 436430 → ∃ k, Dispuesto θ B b (1+(r+9591)) k t)
    (hs : Routed F 2400 9591 436430 x)
    (hf : ∀ y∈F, Offers y) (hn : 2^M*B≤N)
    (he : 399922 + (440229+K) = M) (hl : 266 + (440229+K) = L) :
    ∃ U : Finset ℕ, N≤2^L*B*U.card ∧ (∀ n∈U, Meta θ B b N n) ∧
      ∀ n∈U, ∃ j, tmap^[j] n=x := by
  obtain ⟨t,ht,hy,htx,tr,_⟩ := hs.receiver hv.camino.pos
  have hu' := precio_alto hv tr hu
  obtain ⟨k,hk⟩ := hd t tr
  rw [← he] at hn
  have hgap := Gate.large_of_seed hu' hn
  have hw := hf _ hy N t (hk.minimo (ho.pos.trans_le hb)).1 rfl (at_level ht hgap)
  have hmin : 3*t ≤ N := (Nat.mul_le_mul_right t
    ((by decide : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) (by decide : 2≤399922)))).trans hgap
  obtain ⟨U,hU,hsub,hh⟩ := fuentes ho hb hw hk hmin
  refine ⟨U,hU.trans (Nat.mul_le_mul_right _ ?_),hsub,?_⟩
  · rw [← hl,pow_add,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hu'
  intro n h'
  obtain ⟨j,hj⟩ := hh n h'
  exact ⟨436430+j,by rw [Function.iterate_add_apply,hj,htx]⟩

theorem en_hoja (ho : Odd b) (hb : b≤B) (h : Salida b B R u)
    (hv : Banda u x r e (2^19000)) (hu : u≤2^K*B) (hr : r≤420000)
    (hp : θ → 429591≤R) (hx : B≤64*x) (hs : Routed F 2400 9591 436430 x)
    (hf : ∀ y∈F, Offers y) (hn : 2^M*B≤N)
    (he : 399922 + (440229+K) = M) (hl : 266 + (440229+K) = L) :
    ∃ U : Finset ℕ, N≤2^L*B*U.card ∧ (∀ n∈U, Meta θ B b N n) ∧
      ∀ n∈U, ∃ j, tmap^[j] n=x :=
  reune_hoja ho hb hv hu (fun _ => dispuesto h hv hr hp hx) hs hf hn he hl

#print axioms reune_hoja
#print axioms separadas
#print axioms agrupar
#print axioms en_hoja
end
end Ratón.Tronco
