import PotenciaFallos

/- Visitas antes de la mitad del ancho. Cada destino admite a lo
   sumo dos preimágenes inmediatas, determinadas por la paridad. -/
namespace Visitas
open Salidas Reinicios Finset Real
noncomputable section
open scoped Classical
variable {x y k m : ℕ}

theorem vuelve (h : T x=T y) (p : x%2=y%2) : x=y := by
  unfold T at h
  rw [p] at h
  split at h <;> omega

theorem imagen_doble (s : Finset ℕ) : #s ≤ #(s.image T)*2 := by
  have a : #s ≤ #((s.image T) ×ˢ (range 2)) := by
    apply card_le_card_of_injOn (fun x => (T x,x%2))
    · intro i hi
      exact mem_product.mpr ⟨mem_image_of_mem _ hi,mem_range.mpr (Nat.mod_lt i (by decide : 0<2))⟩
    · intro i _ j _ h
      exact vuelve (congrArg Prod.fst h) (congrArg Prod.snd h)
  simpa only [card_product,card_range] using a

theorem breves (s : Finset ℕ) (e : ∀ x∈s, ∃ j≤k, iterar j x=y) :
    #s < 2^(k+1) := by
  induction k generalizing s with
  | zero =>
    have a : s ⊆ {y} := by
      intro x hx
      obtain ⟨j,l,t⟩ := e x hx
      rw [show j=0 by omega,iterar] at t
      exact mem_singleton.mpr t
    have := card_le_card a
    rw [card_singleton] at this
    omega
  | succ k ih =>
    let t := s.erase y
    have v : ∀ x∈t.image T, ∃ j≤k, iterar j x=y := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨h,l⟩ := mem_erase.mp hu
      obtain ⟨j,b,c⟩ := e u l
      cases j with
      | zero => exact False.elim (h c)
      | succ j => exact ⟨j,by omega,c⟩
    have h := ih _ v
    have p := imagen_doble t
    have f : #s ≤ #t+1 := by
      by_cases g : y∈s
      · rw [show t=s.erase y by rfl,card_erase_of_mem g]
        omega
      · rw [show t=s.erase y by rfl,erase_eq_of_notMem g]
        omega
    rw [pow_succ _ (k+1)]
    omega

theorem destinos (s a : Finset ℕ) (e : ∀ x∈s, ∃ y∈a, ∃ j≤k, iterar j x=y) :
    #s ≤ #a*2^(k+1) := by
  let t := fun y => s.filter (fun x => ∃ j≤k, iterar j x=y)
  have v : s ⊆ a.biUnion t := by
    intro x hx
    obtain ⟨y,l,p⟩ := e x hx
    exact mem_biUnion.mpr ⟨y,l,mem_filter.mpr ⟨hx,p⟩⟩
  apply (card_le_card v).trans
  apply card_biUnion_le.trans
  have u := sum_le_card_nsmul a (fun y => #(t y)) (2^(k+1))
    (fun y _ => (breves (t y) (y:=y) (k:=k) (fun _ hx => (mem_filter.mp hx).2)).le)
  simpa using u

def exDestinos : ℝ := 249/500

theorem temprana (s a : Finset ℕ) (g : (#a:ℝ) ≤ (2:ℝ)^(exDestinos*m))
    (e : ∀ x∈s, ∃ y∈a, ∃ j, 2*j<m ∧ iterar j x=y) :
    (#s:ℝ) ≤ 2*techo m := by
  have h : ∀ x∈s, ∃ y∈a, ∃ j≤m/2, iterar j x=y := by
    intro x hx
    obtain ⟨y,u,j,b,v⟩ := e x hx
    exact ⟨y,u,j,by omega,v⟩
  have t : (#s:ℝ) ≤ (#a:ℝ)*2^(m/2+1) := by exact_mod_cast destinos s a h
  apply t.trans
  apply (mul_le_mul_of_nonneg_right g (by positivity)).trans
  rw [pow_succ,←mul_assoc,mul_comm _ 2,techo,←rpow_natCast 2 (m/2),
      ←rpow_add (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have r : 2*(↑(m/2:ℕ):ℝ) ≤ m := by exact_mod_cast (show 2*(m/2)≤m by omega)
  unfold exDestinos exponente
  linarith only [r]

end
end Visitas

#print axioms Visitas.breves
#print axioms Visitas.destinos
#print axioms Visitas.temprana
