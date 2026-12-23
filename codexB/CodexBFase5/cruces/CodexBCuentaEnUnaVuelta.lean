import CodexBDosRestosDeFila

/- Codex B · Dos recuentos elementales. Una progresión tiene
   un término por vuelta. En una unión disjunta se suman los
   recuentos de cada pieza. -/
namespace CodexBCuentaEnUnaVuelta
open CodexBArranque
open scoped Classical
variable {r u v b n k : ℕ} {α : Type*} {P0 : ℕ → Prop}

noncomputable def conjunto (P0 : ℕ → Prop) (n : ℕ) := (Finset.range n).filter P0

theorem pertenece : k∈conjunto P0 n ↔ k<n ∧ P0 k := by
  rw [conjunto,Finset.mem_filter,Finset.mem_range]

theorem resta (p : u<b) (j k : ℕ) : u+b*j<b*k ↔ j<k := by
  constructor
  · intro g;by_contra! f;have := Nat.mul_le_mul_left b f;omega
  intro g
  have := Nat.mul_le_mul_left b g
  rw [Nat.mul_succ] at this;omega

theorem recta (h : u<b) (p : ∀ x, P0 x ↔ ∃ j, x=u+b*j) (n : ℕ) :
    (conjunto P0 (b*n)).card=n := by
  have g : conjunto P0 (b*n)=(Finset.range n).image (fun j=>u+b*j) := by
    ext x
    rw [pertenece,p,Finset.mem_image]
    constructor
    · rintro ⟨l,j,rfl⟩
      exact ⟨j,Finset.mem_range.mpr ((resta h _ _).mp l),rfl⟩
    rintro ⟨j,m,rfl⟩
    exact ⟨(resta h _ _).mpr (Finset.mem_range.mp m),j,rfl⟩
  have i : Function.Injective (fun j : ℕ=>u+b*j) := by
    intro x y e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<b) (Nat.add_left_cancel e)
  rw [g,Finset.card_image_of_injective _ i,Finset.card_range]

theorem por_padre (g : Padre r) (h : u<b)
    (p : ∀ x, P0 x ↔ ∃ j, x=P r (u+b*j)) (n : ℕ) :
    (conjunto P0 (589824*(b*n))).card=n := by
  rw [←mul_assoc]
  have e : P r u<589824*b := (resta (CodexBTachaPadres.padres.2 _ g).2 _ _).mpr h
  apply recta e
  intro x
  rw [p]
  simp only [P,mul_add,←add_assoc,←mul_assoc]

theorem union (F : α → ℕ → Prop) (n : ℕ) (L : List α)
    (g : L.Nodup) (h : ∀ a∈L, ∀ b∈L, ∀ x, F a x → F b x → a=b) :
    (conjunto (fun x=>∃ a∈L, F a x) n).card=
      (L.map (fun a=>(conjunto (F a) n).card)).sum := by
  induction L with
  | nil => simp [conjunto]
  | cons a L ih =>
    have e : conjunto (fun x=>∃ b∈a::L, F b x) n=
        conjunto (F a) n ∪ conjunto (fun x=>∃ b∈L, F b x) n := by
      ext x
      simp only [Finset.mem_union,pertenece,List.mem_cons]
      constructor
      · rintro ⟨u,b,(rfl|m),p⟩
        · exact .inl ⟨u,p⟩
        exact .inr ⟨u,b,m,p⟩
      rintro (⟨u,p⟩|⟨u,b,m,p⟩)
      · exact ⟨u,a,.inl rfl,p⟩
      exact ⟨u,b,.inr m,p⟩
    obtain ⟨l,v⟩ := List.nodup_cons.mp g
    have d : Disjoint (conjunto (F a) n) (conjunto (fun x=>∃ b∈L, F b x) n) := by
      apply Finset.disjoint_left.mpr
      intro x i j
      obtain ⟨b,m,q⟩ := (pertenece.mp j).2
      have u := h a (by simp) b (List.mem_cons_of_mem _ m) x (pertenece.mp i).2 q
      exact l (u.symm ▸ m)
    rw [e,Finset.card_union_of_disjoint d,List.map_cons,List.sum_cons]
    exact congrArg (_+·) (ih v (fun b i c j=>h b (List.mem_cons_of_mem _ i) c
      (List.mem_cons_of_mem _ j)))

end CodexBCuentaEnUnaVuelta
#print axioms CodexBCuentaEnUnaVuelta.recta
#print axioms CodexBCuentaEnUnaVuelta.por_padre
#print axioms CodexBCuentaEnUnaVuelta.union
