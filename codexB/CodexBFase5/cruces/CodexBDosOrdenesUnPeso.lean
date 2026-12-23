import CodexBSemillaDeProgresion

/- Codex B · Impar-par y par-impar tienen el mismo plazo y el
   mismo peso. Sus imágenes, multiplicadas por cuatro, se separan
   una unidad. En un módulo coprimo con seis esa libertad basta. -/
namespace CodexBDosOrdenesUnPeso
open CodexBSemillaDeProgresion
open Set
variable {a M h q d p z k b x y : ℕ} {S V : Set ℕ}
set_option maxHeartbeats 1400000

def afin (q k b x : ℕ) := (k*x+b)%q

theorem tamano (q : ℕ) : (Iio q).ncard=q := by
  rw [show Iio q=(↑(Finset.range q) : Set ℕ) by ext a;simp,Set.ncard_coe_finset,Finset.card_range]

theorem inyeccion (c : Nat.Coprime k q) (s : S⊆Iio q) (b : ℕ) :
    InjOn (afin q k b) S := by
  intro x e y f t
  have v : x ≡ y [MOD q] := Nat.ModEq.cancel_left_of_coprime c.symm
    (Nat.ModEq.add_right_cancel' b t)
  rwa [Nat.ModEq,Nat.mod_eq_of_lt (s e),Nat.mod_eq_of_lt (s f)] at v

theorem fija (l : 0<q) (c : Nat.Coprime k q) (b x : ℕ) :
    ∃ y<q, k*y+b ≡ x [MOD q] := by
  have m : MapsTo (afin q k b) (Iio q) (Iio q) := fun _ _=>Nat.mod_lt _ l
  have g := ((Set.finite_Iio q).injOn_iff_bijOn_of_mapsTo m).mp
    (inyeccion c (Set.Subset.refl _) b)
  obtain ⟨y,t,u⟩ := g.surjOn (show x%q∈Iio q from Nat.mod_lt _ l)
  exact ⟨y,t,u⟩

theorem circulo (l : 0<q) (s : S.Nonempty) (t : ∀ x∈S, (x+1)%q∈S) :
    Iio q⊆S := by
  obtain ⟨x,e⟩ := s
  have h (n : ℕ) : (x+1+n)%q∈S := by
    induction n with
    | zero => simpa using t x e
    | succ n ih =>
      rw [←Nat.add_assoc,←Nat.mod_add_mod]
      exact t _ ih
  intro y a
  have k := h (q*(x+1)+y-(x+1))
  have p := Nat.le_mul_of_pos_left (x+1) l
  rwa [Nat.add_sub_of_le (by omega : x+1≤q*(x+1)+y),Nat.mul_add_mod,Nat.mod_eq_of_lt a] at k

theorem crece (l : 0<q) (c : Nat.Coprime 3 q) (s : S⊆Iio q) (t : V⊆Iio q)
    (e : S.Nonempty)
    (f : ∀ x∈S, ∃ v∈V, 4*v ≡ 3*x+1 [MOD q])
    (g : ∀ x∈S, ∃ v∈V, 4*v ≡ 3*x+1+1 [MOD q]) :
    min q (S.ncard+1)≤V.ncard := by
  let U := afin q 3 1 '' S
  let W := (fun y=>4*y%q) '' V
  have b : U⊆W := by
    rintro _ ⟨x,h,rfl⟩
    obtain ⟨v,a,r⟩ := f x h
    exact ⟨v,a,r⟩
  have m : U.ncard=S.ncard := (inyeccion c s 1).ncard_image
  have j : V.Finite := (Set.finite_Iio q).subset t
  have k : W.ncard≤V.ncard := Set.ncard_image_le j
  by_cases z : S.ncard<V.ncard
  · omega
  have u : U=W := Set.eq_of_subset_of_ncard_le b (by omega) (j.image _)
  have a : Iio q⊆U := by
    apply circulo l (e.image _)
    rintro _ ⟨x,r,rfl⟩
    obtain ⟨v,h,d⟩ := g x r
    change ((3*x+1)%q+1)%q∈U
    rw [Nat.mod_add_mod,u]
    exact ⟨v,h,d⟩
  have r := Set.ncard_le_ncard a (((Set.finite_Iio q).subset s).image (afin q 3 1))
  rw [tamano] at r
  rw [u] at m
  change q≤U.ncard at r
  rw [u] at r
  omega

theorem pareja (o : Nat.Coprime 2 q) (s : Semilla a M h q d p z) :
    (∃ y, Semilla a M h q (d+2) (p+1) y ∧ 4*y ≡ 3*z+1 [MOD q]) ∧
    (∃ y, Semilla a M h q (d+2) (p+1) y ∧ 4*y ≡ 3*z+1+1 [MOD q]) := by
  constructor
  · obtain ⟨x,g,u,_⟩ := impar o s
    obtain ⟨y,t,v⟩ := par o g
    refine ⟨y,t,?_⟩
    rw [show 4*y=2*(2*y) by ring]
    exact (v.mul_left 2).trans u
  obtain ⟨x,g,u⟩ := par o s
  obtain ⟨y,t,v,_⟩ := impar o g
  refine ⟨y,t,?_⟩
  rw [show 4*y=2*(2*y) by ring]
  have m := v.mul_left 2
  rw [show 2*(3*x+1)=3*(2*x)+1+1 by ring] at m
  exact m.trans (((u.mul_left 3).add_right 1).add_right 1)

end CodexBDosOrdenesUnPeso
#print axioms CodexBDosOrdenesUnPeso.tamano
#print axioms CodexBDosOrdenesUnPeso.inyeccion
#print axioms CodexBDosOrdenesUnPeso.fija
#print axioms CodexBDosOrdenesUnPeso.circulo
#print axioms CodexBDosOrdenesUnPeso.crece
#print axioms CodexBDosOrdenesUnPeso.pareja
