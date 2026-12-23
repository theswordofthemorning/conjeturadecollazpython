import CodexBDosRelojesLibres

/- Codex B · En R≤x<2R basta la tabla de viajeros menores que
   4R. Para los errores importan los que aún están sobre R en K. -/
namespace CodexBCuentaLosDosRelojes
open Salidas (iterar)
open CodexBDosRelojesLibres
open CodexBMarcaDelVisitante (marca origen)
open Finset
open scoped Classical
attribute [local irreducible] Salidas.T iterar
variable {R K k D N M : ℕ}

noncomputable def errores (K N : ℕ) := (range N).filter (fun x=>¬acierta K x)
noncomputable def altos (R K : ℕ) :=
  (range (4*R)).filter (fun x=>R ≤ iterar K x)
noncomputable def bajos (R K : ℕ) :=
  (range (2*R)).filter (fun x=>R≤x ∧ iterar K x<R ∧ ¬acierta K x)

theorem total (a : 6^K<R) (h : 0<K) : #(bajos R K) ≤ #(altos R K)*(K+1) := by
  let s := bajos R K
  let t := altos R K ×ˢ range (K+1)
  have E (x : s) : ∃ z : t, marca R K x.val z.val.1 z.val.2 := by
    obtain ⟨hx,b,l,f⟩ := mem_filter.mp x.property
    obtain ⟨y,q,_,p,u,v,w⟩ := asigna a b h l f
    have m := (Nat.pow_le_pow_left (by decide : 2≤6) K).trans_lt a
    have := mem_range.mp hx
    have z : y<4*R := by omega
    exact ⟨⟨(y,q),mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr z,u⟩,
      mem_range.mpr (Nat.lt_add_one_of_le v)⟩⟩,w⟩
  choose F g using E
  have inj : Function.Injective F := by
    intro x y p
    have q := g x
    rw [p] at q
    exact Subtype.ext (origen q (g y))
  have w : #s ≤ #t := card_le_card_of_injective inj
  simpa only [t,card_product,card_range] using w

theorem tramo (a : 6^K<R) (h : 0<K) :
    #(errores K (2*R)) ≤ #(errores K R)+#(altos R K)*(K+2) := by
  have p : errores K (2*R) ⊆ errores K R ∪ altos R K ∪ bajos R K := by
    intro x b
    obtain ⟨u,v⟩ := mem_filter.mp b
    rcases lt_or_ge x R with l|l
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr l,v⟩))))
    rcases le_or_gt R (iterar K x) with f|f
    · have := mem_range.mp u
      exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),f⟩))))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨u,l,f,v⟩))
  calc
    _ ≤ _ := card_le_card p
    _ ≤ #(errores K R ∪ altos R K)+#(bajos R K) := card_union_le _ _
    _ ≤ #(errores K R)+#(altos R K)+#(altos R K)*(K+1) :=
      Nat.add_le_add (card_union_le _ _) (total a h)
    _ = _ := by ring

theorem binario (h : 0<K) (q : 26*k≤K) (f : 6^K<2^D) :
    #(errores K (2^(D+1)))*2^k ≤
      #(errores K (2^D))*2^k+16*2^D*(K+2) := by
  have p : altos (2^D) K=CodexBColaEntera.altos D 2 K 0 := by
    ext x
    simp only [altos,mem_filter,mem_range,CodexBColaEntera.mem,pow_add,pow_zero,one_mul]
    rfl
  have t : K<D := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by decide : 2≤6) K).trans_lt f)
  have v : #(altos (2^D) K)*2^k ≤ 16*2^D := by
    rcases lt_or_ge k 2 with g|g
    · have u : #(altos (2^D) K)≤4*2^D := (card_filter_le _ _).trans (by simp)
      have m := Nat.pow_le_pow_right (by decide : 0<2) g.le
      exact (Nat.mul_le_mul u m).trans (by ring_nf;omega)
    have w := CodexBColaEntera.cola (A:=2) (r:=0) (k:=k-2) (j:=K) (D:=D)
      (t:=2*k) (by omega) (by omega) (by omega)
    rw [p,show k=k-2+2 by omega,pow_add,←mul_assoc]
    exact (Nat.mul_le_mul_right _ w).trans (by ring_nf;omega)
  rw [pow_succ']
  apply (Nat.mul_le_mul_right _ (tramo f h)).trans
  rw [Nat.add_mul,mul_right_comm _ (K+2)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ v) _

end CodexBCuentaLosDosRelojes

#print axioms CodexBCuentaLosDosRelojes.total
#print axioms CodexBCuentaLosDosRelojes.tramo
#print axioms CodexBCuentaLosDosRelojes.binario
