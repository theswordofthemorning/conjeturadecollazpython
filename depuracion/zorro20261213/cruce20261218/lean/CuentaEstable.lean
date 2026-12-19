import DosMasas

/-!
  Transferencia de la clase entera. Al ignorar los tiempos de entrada
  el grado de longitud admite C=1, independientemente del valor de X.
-/
namespace Certifica
open Finset CollatzLocal CollatzLocal.Ceiling IgualdadIdentitaria Raices
open Auditoria Longitud Ratón.Tronco Desfase
open scoped Classical
noncomputable section
variable {P Q V : ℕ → Prop} {S U : Finset ℕ}
variable {x y z C k a b m X n r N D d M K H : ℕ}
set_option exponentiation.threshold 1000000

theorem relacion (h : Nexo C y z) : Identicos y z := by
  obtain ⟨d,_,_,_,_,j,_,i,_,he⟩ := h
  exact identicos.mpr ⟨_,_,igual_reloj he 0⟩

theorem pasa (m : ℕ) : Pasa C (Identicos m) (Identicos m) :=
  fun _ _ h he => identicos_trans he (relacion h)

theorem cuenta (datos : Datos) (hm : Minimo m) (hn : techoP (rim m)≤N) :
    N ≤ costeP (rim m)*#{y∈range N | Identicos m y} := by
  obtain ⟨a,ho,ha,hu,j,_,he⟩ := proxima hm
  have ht := directa_natural datos ho ha (base_sitio hm hu he) ((menor_techo hu).trans hn)
  refine ht.trans (Nat.mul_le_mul (menor_precio hu) (card_le_card ?_))
  intro y hy
  obtain ⟨hy,_,t,_,hv⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,identicos.mpr ⟨j,t,he.trans hv.symm⟩⟩

def admite (X N M a : ℕ) :=
  techoP (rim X)≤N ∧ Hasta 1 (costeP (rim X)) N M a

theorem aritmetica (datos : Datos) (hm : Minimo m) (hx : m≤X) (hs : admite X N M a) :
    N ≤ 2*costeP (rim m)*cantidadAP (Identicos m) N M a := by
  have hu : 0<rim m := hm.1.trans_le (by unfold rim;omega)
  refine efectivo (pasa m) le_rfl (Nat.mul_pos (Nat.two_pow_pos 423509) hu)
    (hs.2.mono le_rfl (menor_precio (arriba hx))) ?_
  intro Y hy
  have ht := cuenta datos hm (((menor_techo (arriba hx)).trans hs.1).trans hy)
  exact ht

theorem disjuntas {f : ℕ → ℕ} (hs : ∀ m∈S, Minimo m)
    (hc : ∀ m∈S, N≤H*#{i∈U | Identicos m (f i)})
    (hv : ∀ m∈S, ∀ y, Identicos m y → V y) :
    S.card*N≤H*#{i∈U | V (f i)} := by
  let A := fun m => U.filter (fun i => Identicos m (f i))
  have hd : (S : Set ℕ).PairwiseDisjoint A := by
    intro m hm n hn he
    refine disjoint_left.mpr fun i hi hj => he ?_
    exact unico (hs m hm) (hs n hn)
      (identicos_symm (mem_filter.mp hi).2) (identicos_symm (mem_filter.mp hj).2)
  calc
    _ = ∑ _m∈S,N := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ m∈S,H*(A m).card := sum_le_sum hc
    _ = H*(S.biUnion A).card := by rw [←mul_sum,card_biUnion hd]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro i hi
      obtain ⟨m,hm,h⟩ := mem_biUnion.mp hi
      obtain ⟨hi,he⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hi,hv m hm _ he⟩

#print axioms relacion
#print axioms cuenta
#print axioms aritmetica
#print axioms disjuntas
end
end Certifica
