import CuentaEstable

/-!
  Una muestra sólo necesita exhibir positivos de una propiedad estable.
  Se pueden elegir por separado los plazos de cada origen y la técnica
  del certificado. El resultado incluye una cuenta de clases distintas.
-/
namespace Certifica
open Finset CollatzLocal CollatzLocal.Ceiling IgualdadIdentitaria Raices
open Auditoria Longitud Ratón.Tronco Desfase
open scoped Classical
noncomputable section
variable {P Q V : ℕ → Prop} {S U : Finset ℕ}
variable {x y z C k a b m X n r N D d M K H : ℕ}
set_option exponentiation.threshold 1000000

def excepciones (P : ℕ → Prop) (X : ℕ) :=
  (range (X+1)).filter fun m => Minimo m ∧ ¬P m

theorem cubre (hp : Estable P) (hv : ∀ y, V y → P y)
    (hm : m∈excepciones P X) (he : Identicos m y) : ¬V y :=
  fun h => (mem_filter.mp hm).2.2 (hp _ _ (identicos.mp (identicos_symm he)) (hv _ h))

theorem simple (datos : Datos) (hp : Estable P) (hv : ∀ y, V y → P y)
    (hn : techoP (rim X)≤N) :
    (excepciones P X).card*N ≤ costeP (rim X)*#{y∈range N | ¬V y} := by
  have he := disjuntas (U:=range N) (S:=excepciones P X) (H:=costeP (rim X)) (N:=N)
    (f:=id) (V:=fun y => ¬V y) (fun _ h => (mem_filter.mp h).2.1)
    (hv:=fun _ h _ => cubre hp hv h)
  suffices h : ∀ m∈excepciones P X, N≤costeP (rim X)*#{i∈range N | Identicos m (id i)} by
    convert! he h using 1
    congr 2
    ext i
    simp
  intro m h
  have hx := arriba (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1))
  exact (cuenta datos (mem_filter.mp h).2.1 ((menor_techo hx).trans hn)).trans
    (Nat.mul_le_mul_right _ (menor_precio hx))

theorem tasa (datos : Datos) (hp : Estable P) (hv : ∀ y, V y → P y)
    (hs : admite X N M a) :
    (excepciones P X).card*N ≤ 2*costeP (rim X)*cantidadAP (fun y => ¬ V y) N M a := by
  apply disjuntas (f:=fun i => M*i+a) (V:=fun y => ¬V y)
    (fun _ h => (mem_filter.mp h).2.1) _ (fun _ h _ => cubre hp hv h)
  intro m h
  have hx := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)
  exact ancho (aritmetica datos (mem_filter.mp h).2.1 hx hs) (menor_precio (arriba hx))

theorem hasta (hp : Estable P) (h : (excepciones P X).card*N<N) :
    ∀ x, 0<x → x≤X → P x := by
  intro x hx ht
  obtain ⟨m,hm,he,hle⟩ := Raices.existe hx
  by_contra hn
  have h1 : m∈excepciones P X := mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (hle.trans ht)),hm,fun h => hn (hp _ _ (identicos.mp (identicos_symm he)) h)⟩
  exact h.not_ge (Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨m,h1⟩))

theorem prueba (datos : Datos) (hp : Estable P) (hv : ∀ y, V y → P y) (hs : admite X N M a)
    (hc : 2*costeP (rim X)*cantidadAP (fun y => ¬ V y) N M a<N) :
    ∀ x, 0<x → x≤X → P x := hasta hp ((tasa datos hp hv hs).trans_lt hc)

theorem periodos (datos : Datos) (hs : admite X N M a)
    (hc : 2*costeP (rim X)*cantidadAP (fun y => ¬ repitio y) N M a<N) :
    ∀ x, 0<x → x≤X → Futuro.repite x :=
  prueba datos (fun _ _ he => (Desfase.misma (identicos.mpr he)).mp)
    (fun _ => avisa) hs hc

theorem colapso (datos : Datos) (hs : admite X N M a)
    (hc : 2*costeP (rim X)*cantidadAP (fun y => ¬ unidad y) N M a<N) :
    ∀ x, 0<x → x≤X → LlegaA1 x := by
  refine prueba datos ?_ (fun _ => alcanza) hs hc
  intro u v he hu
  exact (llega_a_1_iff _).mpr (identicos_trans (identicos_symm (identicos.mpr he))
    ((llega_a_1_iff _).mp hu))

#print axioms simple
#print axioms tasa
#print axioms prueba
#print axioms periodos
#print axioms colapso
end
end Certifica
