import CodexBMarcaDelVisitante

/- Codex B · El umbral se cambia en cada intervalo binario.
   El coste de permitir un reloj libre es a lo sumo lineal en K
   por encima del número de viajeros que acaban altos. -/
namespace CodexBErroresDelReloj
open Salidas (iterar)
open CodexBRelojSinCota CodexBMarcaDelVisitante
open Finset
open scoped Classical
attribute [local irreducible] Salidas.T iterar
variable {x w y R j K q k D N : ℕ}

def riesgo (K x : ℕ) := x≤iterar K x ∨ fallo K x
noncomputable def errores (K N : ℕ) := (range N).filter (riesgo K)
noncomputable def altos (R K : ℕ) :=
  (range (2*R)).filter (fun x=>R≤iterar K x)
noncomputable def bajos (R K : ℕ) :=
  (range (2*R)).filter (fun x=>R≤x ∧ iterar K x<R ∧ fallo K x)

theorem total (a : 0<R) (h : 0<K) : #(bajos R K) ≤ #(altos R K)*(K+1) := by
  let s := bajos R K
  let t := altos R K ×ˢ range (K+1)
  have E (x : s) : ∃ z : t, marca R K x.val z.val.1 z.val.2 := by
    obtain ⟨hx,b,l,f⟩ := mem_filter.mp x.property
    obtain ⟨y,q,_,p,u,v,w⟩ := asigna a b h l f
    exact ⟨⟨(y,q),mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (p.trans (mem_range.mp hx)),u⟩,mem_range.mpr (Nat.lt_add_one_of_le v)⟩⟩,w⟩
  choose F g using E
  have inj : Function.Injective F := by
    intro x y p
    have q := g x
    rw [p] at q
    exact Subtype.ext (origen q (g y))
  have w : #s ≤ #t := card_le_card_of_injective inj
  simpa only [t,card_product,card_range] using w

theorem tramo (a : 0<R) (h : 0<K) :
    #(errores K (2*R)) ≤ #(errores K R)+#(altos R K)*(K+2) := by
  have p : errores K (2*R) ⊆ errores K R ∪ altos R K ∪ bajos R K := by
    intro x b
    obtain ⟨u,v⟩ := mem_filter.mp b
    rcases lt_or_ge x R with l|l
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr l,v⟩))))
    rcases le_or_gt R (iterar K x) with f|f
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨u,f⟩))))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨u,l,f,v.resolve_left (not_le_of_gt (f.trans_le l))⟩))
  calc
    _ ≤ _ := card_le_card p
    _ ≤ #(errores K R ∪ altos R K)+#(bajos R K) := card_union_le _ _
    _ ≤ #(errores K R)+#(altos R K)+#(altos R K)*(K+1) :=
      Nat.add_le_add (card_union_le _ _) (total a h)
    _ = _ := by ring

theorem binario (h : 0<K) (q : 26*k≤K) (f : K≤D+1) :
    #(errores K (2^(D+1)))*2^k ≤
      #(errores K (2^D))*2^k+4*2^D*(K+2) := by
  have p : altos (2^D) K=CodexBColaEntera.altos D 1 K 0 := by
    ext x
    simp only [altos,mem_filter,mem_range,CodexBColaEntera.mem,pow_add,pow_one,pow_zero,one_mul]
  have v := CodexBColaEntera.cola (A:=1) (r:=0) (k:=k) (j:=K) (D:=D)
    (t:=2*k) (by omega) (by omega) (by omega)
  rw [pow_succ']
  apply (Nat.mul_le_mul_right _ (tramo (by positivity) h)).trans
  rw [Nat.add_mul,p,mul_right_comm _ (K+2)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ v) _

end CodexBErroresDelReloj

#print axioms CodexBErroresDelReloj.total
#print axioms CodexBErroresDelReloj.tramo
#print axioms CodexBErroresDelReloj.binario
