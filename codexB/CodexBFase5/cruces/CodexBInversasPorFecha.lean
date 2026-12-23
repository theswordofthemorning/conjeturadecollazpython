import CodexBBloquesDeCuarentaYTres

/- Codex B · Si se alcanza un corte antes de la fecha d,
   todo el grupo con ese corte aporta menos de 2^d casos,
   incluso si se dejan libres los tamaños de los visitantes. -/
namespace CodexBInversasPorFecha
open Finset
open Salidas (iterar)
open Reinicios (alzar peso)
open CodexBRedPorPrimerCorte (sigue salida grupo unica)
open CodexBVentanaPorCortes (visto desde_grupo)
open CodexBCorteObligado (evita evita_si L)
open CodexBBloquesDeCuarentaYTres (residuos)
open scoped Classical
attribute [local irreducible] Salidas.T iterar peso
variable {x y z i d N n a : ℕ} {s : Finset ℕ}

theorem mismo (p : iterar i x=iterar i y) (q : x%2^i=y%2^i) : x=y := by
  have g := Nat.mod_add_div x (2^i)
  have h := Nat.mod_add_div y (2^i)
  rw [q] at g
  rw [←h,←g,(alzar _ _ _).1,(alzar _ _ _).1] at p
  have e := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^peso i (y%2^i))
    (Nat.add_left_cancel p)
  rw [←g,e,h]

theorem por_fecha (p : ∀ x∈s, ∃ i<d, iterar i x=z) : #s<2^d := by
  induction d generalizing s with
  | zero =>
    have h : s=∅ := eq_empty_iff_forall_notMem.mpr fun x b=>by
      obtain ⟨_,l,_⟩ := p x b
      omega
    simp [h]
  | succ d ih =>
    let b (x : ℕ) := iterar d x=z
    have m : #(s.filter b) ≤ #(range (2^d)) := by
      apply Finset.card_le_card_of_injOn (fun x=>x%2^d)
      · exact fun x _=>mem_range.mpr (Nat.mod_lt _ (by positivity))
      intro x h y k e
      exact mismo ((show iterar d x=z from (mem_filter.mp h).2).trans
        (show iterar d y=z from (mem_filter.mp k).2).symm) e
    rw [card_range] at m
    have q : #(s.filter (fun x=>¬b x))<2^d := by
      apply ih
      intro x f
      obtain ⟨g,h⟩ := mem_filter.mp f
      obtain ⟨i,t,e⟩ := p x g
      exact ⟨i,by by_contra! l;exact h (by unfold b;rw [show d=i by omega];exact e),e⟩
    have := card_filter_add_card_filter_not (s:=s) b
    rw [pow_succ]
    omega

theorem sale {p : ℕ → Prop} (h : ¬sigue p x d) : ∃ i<d, salida p x (iterar i x) := by
  unfold sigue at h
  push Not at h
  let i := Nat.find h
  have g : i<d ∧ ¬p (iterar i x) := Nat.find_spec h
  refine ⟨i,g.1,⟨i,?_,rfl⟩,g.2⟩
  intro k l
  exact of_not_not fun a=>Nat.find_min h l ⟨l.trans g.1,a⟩

theorem con_corte (p : ∀ x∈s, CodexBRedDePlazo.grupo 44 x z ∧ ¬sigue (visto 44) x d) :
    #s<2^d := by
  rcases s.eq_empty_or_nonempty with e|⟨x,g⟩
  · rw [e,card_empty];positivity
  obtain ⟨j,_,a⟩ := sale (p x g).2
  apply por_fecha (z:=iterar j x)
  intro y h
  obtain ⟨i,l,c⟩ := sale (p y h).2
  have f := (grupo a).mp (desde_grupo (.trans _ _ _ (p x g).1 (.symm _ _ (p y h).1)))
  exact ⟨i,l,unica c f⟩

theorem sin_corte (a N n : ℕ) {s : Finset ℕ}
    (p : ∀ x∈s, x<N ∧ sigue (visto 44) (a+x) (43*n)) :
    #s≤(L-1)^n*(N/L^n+1) := by
  apply le_trans (b:= (L-1)^n * #(range (N/L^n+1))) _ (by rw [card_range])
  apply Finset.card_le_mul_card_image_of_maps_to (f:=fun x=>x/L^n)
  · exact fun x g=>mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (p x g).1.le))
  intro b _
  apply residuos _ _ (fun x=>a+x)
  · intro x g
    exact evita_si (p x (mem_filter.mp g).1).2
  intro x hx y hy h
  have e : x%L^n=y%L^n := Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) h
  have f : x/L^n=y/L^n := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  exact (Nat.mod_add_div x (L^n)).symm.trans (by rw [e,f,Nat.mod_add_div])

end CodexBInversasPorFecha
#print axioms CodexBInversasPorFecha.por_fecha
#print axioms CodexBInversasPorFecha.con_corte
#print axioms CodexBInversasPorFecha.sin_corte
