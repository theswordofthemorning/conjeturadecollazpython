import CodexBRegresaPorUves

/- Codex B · Basta una sola fila en común, en cualquiera de los
   extremos, a igual duración total medida en T. No hace falta
   conocer el peso ni la lista para garantizar la unicidad. -/
namespace CodexBExtremosUnicos
open CodexBTextoDeUves CodexBLecturaUnica CodexBRegresaPorUves CodexBUltimoBrazo
variable {x y z w : ℕ} {L K : List Pieza}

theorem retrocede (p : plena L) (q : plena K) (t : largo L=largo K)
    (h : vuelve L z x) (g : vuelve K z y) : L=K ∧ x=y := by
  induction L generalizing z K with
  | nil =>
    cases K with
    | nil => exact ⟨rfl,Eq.trans h (Eq.symm g)⟩
    | cons d K => cases d <;> simp only [largo,paso] at t <;> omega
  | cons d L ih =>
    cases K with
    | nil => cases d <;> simp only [largo,paso] at t <;> omega
    | cons e K =>
      obtain ⟨u,a,b⟩ := (cabeza _ _ _ _).mp h
      obtain ⟨v,c,f⟩ := (cabeza _ _ _ _).mp g
      rw [largo,largo] at t
      obtain ⟨rfl,rfl⟩ := ultima (p d (by simp)) (q e (by simp)) a c b f t
      obtain ⟨rfl,rfl⟩ := ih (fun k l=>p k (List.mem_cons_of_mem _ l))
        (fun k l=>q k (List.mem_cons_of_mem _ l)) (Nat.add_left_cancel t) b f
      exact ⟨rfl,rfl⟩

theorem ultima_V (t : largo L=largo K) (h : lee L x z) (g : lee K y w) (v : V z=V w) :
    lista L=lista K ∧ x=y := by
  have e : z=w := by rw [V,V] at v;omega
  subst w
  have a : vuelve (lista L).reverse z x := by rw [vuelve,List.reverse_reverse,conserva];exact h
  have b : vuelve (lista K).reverse z y := by rw [vuelve,List.reverse_reverse,conserva];exact g
  obtain ⟨u,l⟩ := retrocede (fun d p=>completa L d (List.mem_reverse.mp p))
    (fun d p=>completa K d (List.mem_reverse.mp p)) (by rw [al_reves,al_reves,suma,suma,t]) a b
  exact ⟨by simpa only [List.reverse_reverse] using congrArg List.reverse u,l⟩

theorem o_iguales_o_disjuntas (t : largo L=largo K) (h : lee L x z) (g : lee K y w) (v : x=y ∨ z=w) :
    x=y ∧ z=w ∧ lista L=lista K ∧ (∀ a b, lee L a b ↔ lee K a b) := by
  have a : x=y ∧ z=w ∧ lista L=lista K := by
    rcases v with rfl|rfl
    · have n := unica t h g
      exact ⟨rfl,n.2,n.1⟩
    have n := ultima_V t h g rfl
    exact ⟨n.2,rfl,n.1⟩
  exact ⟨a.1,a.2.1,a.2.2,fun u v=>by rw [←conserva L,←conserva K,a.2.2]⟩

end CodexBExtremosUnicos
#print axioms CodexBExtremosUnicos.retrocede
#print axioms CodexBExtremosUnicos.ultima_V
#print axioms CodexBExtremosUnicos.o_iguales_o_disjuntas
