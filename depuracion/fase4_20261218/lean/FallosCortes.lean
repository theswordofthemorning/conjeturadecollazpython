import AnchoCorte

/- Se cubren primero los fallos con la misma pareja de fecha y peso.
   Después se suman dos familias finitas, incluso si se solapan. -/
namespace Visitas
open Salidas Reinicios Finset TablaCritica
noncomputable section
open scoped Classical

def Incide (m b w x : ℕ) : Prop :=
  Record b x ∧ peso b x=w ∧ 0≤ancho m b x ∧ ¬ Ventana m (largo m b x) (iterar b x)

variable {m b w x z u : ℕ}

theorem mismo_largo (m : ℕ) (v : peso b x=peso b z) : largo m b x=largo m b z := by
  rw [largo,largo,ancho,ancho,perdida,perdida,v]

theorem pareja (s : Finset ℕ) (hs : ∀ x∈s, u≤x ∧ x<u+2^m)
    (e : ∀ x∈s, Incide m b w x) :
    (#s:ℝ)*(2:ℝ)^(d*m) ≤ (b+1:ℝ)*(b+3)*(constante*(m+1:ℝ)*2^m) := by
  have c := constante_nn
  rcases s.eq_empty_or_nonempty with f|⟨x,f⟩
  · rw [f,card_empty,Nat.cast_zero,zero_mul]
    positivity
  let L := largo m b x
  have k : Escala b w m L := escala (e _ f).1 (e _ f).2.2.1 (e _ f).2.1
  let t := s.image (iterar b)
  have y : ∀ y∈t, ¬ Ventana m L y := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have l : L=largo m b j := mismo_largo m ((e _ f).2.1.trans (e _ hj).2.1.symm)
    rw [l]
    exact (e _ hj).2.2.2
  have g : ∀ y∈t, ∀ z∈t, y<z+(b+3)*2^L := by
    intro y hy z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact amplitud k (e _ hj).1 (e _ hj).2.1 (e _ hi).2.1 (hs _ hj).1 (hs _ hj).2 (hs _ hi).1
  have l := ventana_mala t y g
  rw [Nat.cast_add,Nat.cast_ofNat] at l
  have r : (2:ℝ)^L * #s ≤ (b+1:ℝ)*2^m*#t := by
    exact_mod_cast reunir k s (fun i hi => ⟨(e _ hi).1,(e _ hi).2.1⟩)
  have a : (L:ℝ)≤m := by exact_mod_cast k.cabe
  apply le_of_mul_le_mul_left _ (by positivity : 0<(2:ℝ)^L)
  calc
    _ = ((2:ℝ)^L*#s)*(2:ℝ)^(d*m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right r (by positivity)
    _ = (b+1:ℝ)*2^m*((#t:ℝ)*2^(d*m)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left l (by positivity)
    _ = (2:ℝ)^L * ((b+1:ℝ)*(b+3)*(constante*(L+1:ℝ)*2^m)) := by ring
    _ ≤ _ := by gcongr

theorem union_acotada {s : Finset ℕ} {r : ℕ} {F K : ℝ} (p : 0≤F)
    {P : ℕ → ℕ → Prop} (hs : ∀ x∈s, ∃ i<r, P i x)
    (h : ∀ i<r, ∀ t : Finset ℕ, t ⊆ s → (∀ x∈t, P i x) → (#t:ℝ)*F ≤ K) :
    (#s:ℝ)*F ≤ r*K := by
  let t := fun i => s.filter (P i)
  have a : s ⊆ (range r).biUnion t := by
    intro x hx
    obtain ⟨i,hi,g⟩ := hs x hx
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hx,g⟩⟩
  have e : (#s:ℝ) ≤ ∑ i∈range r, (#(t i):ℝ) := by
    exact_mod_cast (card_le_card a).trans card_biUnion_le
  apply (mul_le_mul_of_nonneg_right e p).trans
  rw [sum_mul]
  have k := sum_le_card_nsmul (range r) (fun i => (#(t i):ℝ)*F) K
    (fun i hi => h i (mem_range.mp hi) (t i) (filter_subset _ _)
      (fun _ hx => (mem_filter.mp hx).2))
  simpa only [card_range,nsmul_eq_mul] using k

theorem irregulares (s : Finset ℕ) (hs : ∀ x∈s, u≤x ∧ x<u+2^m) (e : ∀ x∈s, ¬ Regular m x) :
    (#s:ℝ)*(2:ℝ)^(d*m) ≤ 19^4*constante*((m:ℝ)+1)^5*2^m := by
  have c := constante_nn
  let r := 19*m+1
  let D := (19:ℝ)*(m+1)
  let K := D^2*(constante*(m+1:ℝ)*2^m)
  let P := fun b x => ∃ w<r, Incide m b w x
  have g : ∀ x∈s, ∃ b<r, P b x := by
    intro x hx
    have v := e x hx
    unfold Regular at v
    push Not at v
    obtain ⟨b,l,f,p,q⟩ := v
    have j := Cota.tope b x
    exact ⟨b,Nat.lt_succ_of_le l,peso b x,Nat.lt_succ_of_le (j.trans l),f,rfl,p,q⟩
  have z : (r:ℝ) ≤ D := by unfold r D; push_cast; linarith
  apply le_trans (b:=(r:ℝ)*(r*K))
  · apply union_acotada (by positivity) g
    intro b hb t ht hv
    apply union_acotada (by positivity) hv
    intro w _ v h l
    apply (pareja v (fun x hx => hs x (ht (h hx))) l).trans
    have p : (b:ℝ)<r := by exact_mod_cast hb
    have j : (r:ℝ)+2 ≤ D := by unfold r D; push_cast; linarith
    have b1 : (b:ℝ)+1 ≤ D := by linarith
    have b3 : (b:ℝ)+3 ≤ D := by
      have u : (b:ℝ)+1≤r := by exact_mod_cast hb
      linarith
    unfold K
    rw [sq]
    gcongr
  · have t : 0≤K := by unfold K D; positivity
    have y : 0≤D := by unfold D; positivity
    apply le_trans (b:=D*(D*K)) (by gcongr)
    unfold K D
    exact le_of_eq (by ring)

end
end Visitas

#print axioms Visitas.pareja
#print axioms Visitas.union_acotada
#print axioms Visitas.irregulares
