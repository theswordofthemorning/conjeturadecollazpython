import Trits11991

/-!
  Se fija una pareja de tiempos para todo el árbol. Esto permite
  inyectar los fallos en las clases ternarias, y luego conservar
  separadas las fuentes para todos los receptores elegidos.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 30000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}

def fechas (f : Ficha) := (f.1,f.2.1)

theorem conFicha {S : Finset Ficha} (h : Lote u (2^L) D u 0 S)
    (hc : i*((D+1)*(2*D+L+1)) < S.card) :
    ∃ r ≤ D, ∃ e, ∃ A : Finset ℕ, i ≤ A.card ∧ ∀ x∈A, (r,e,x)∈S ∧ Banda u x r e (2^L) := by
  let W := range (D+1) ×ˢ range (2*D+L+1)
  have maps : ∀ f ∈ S, fechas f ∈ W := by
    intro f hf
    obtain ⟨hr,hb⟩ := (h f hf).1
    have he := hb.tiempo
    unfold fechas
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have many : ∃ z∈W, i < #{f∈S | fechas f=z} := by
    by_contra! hv
    have he := card_le_mul_card_image_of_maps_to maps i hv
    rw [show W = _ ×ˢ _ by rfl,card_product,card_range,card_range] at he
    exact hc.not_ge he
  obtain ⟨⟨r,e⟩,hw,hi⟩ := many
  let Y := S.filter fun f => fechas f = (r,e)
  have rel : ∀ f ∈ Y, f.1=r ∧ f.2.1=e :=
    fun f hf => Prod.mk.inj (mem_filter.mp hf).2
  have inj : Set.InjOn (fun f : Ficha => f.2.2) ↑Y := by
    intro f hf g hg he
    exact Prod.ext ((rel f hf).1.trans (rel g hg).1.symm)
      (Prod.ext ((rel f hf).2.trans (rel g hg).2.symm) he)
  refine ⟨r,Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hw).1),
    e,Y.image (fun f => f.2.2),?_,?_⟩
  · rw [card_image_of_injOn inj]
    exact hi.le
  intro x hx
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
  rw [←(rel f hf).1,←(rel f hf).2]
  exact ⟨(mem_filter.mp hf).1,(h f (mem_filter.mp hf).1).1.2⟩

theorem fija {S : Finset Ficha} (h : Lote u (2^L) D u 0 S)
    (hc : i*((D+1)*(2*D+L+1)) < S.card) :
    ∃ r ≤ D, ∃ e, ∃ A : Finset ℕ, i ≤ A.card ∧ ∀ x∈A, Banda u x r e (2^L) := by
  obtain ⟨r,hr,e,A,hA,hb⟩ := conFicha h hc
  exact ⟨r,hr,e,A,hA,fun x hx => (hb x hx).2⟩

variable {A₀ : Finset ℕ}

theorem reduce {q : ℕ} (hq : 0<q) (hx : x%3=2) :
    x%3^q = 2 + 3*(x%3^q/3) ∧ x%3^q/3 < 3^(q-1) := by
  have hp : 3^q = 3*3^(q-1) := by rw [← pow_succ',Nat.sub_add_cancel hq]
  have he : x%3^q%3 = 2 := (Nat.mod_mod_of_dvd x (dvd_pow_self _ hq.ne')).trans hx
  have hl := Nat.mod_lt x (by positivity : 0<3^q)
  omega

theorem descarte (hb : ∀ x∈A₀, Banda u x r e X) (hx : X≤3^(2400+R)) :
    A₀.card ≤ #{x∈A₀ | Routed F 2400 R C x} + bad F 2400 R C 2 := by
  let v' := fun x : ℕ => x%3^(2400+R)/3
  have aux (x : ℕ) (h : x ∈ A₀) :=
    reduce (show 0<2400+R by omega) (hb x h).digito
  rw [← card_filter_add_card_filter_not (s:=A₀) (Routed F 2400 R C)]
  refine Nat.add_le_add_left (card_le_card_of_injOn v' ?_ ?_) _
  · intro x h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    obtain ⟨he,hp⟩ := aux x hm
    refine mem_filter.mpr ⟨mem_range.mpr hp,?_⟩
    change ¬ Routed F 2400 R C (2+3*(x%3^(2400+R)/3))
    rw [← he]
    exact fun h' => hn (h'.congr (Nat.mod_modEq x _))
  intro x h y h' hv
  have hs := (mem_filter.mp h).1
  have hs' := (mem_filter.mp h').1
  apply distinta hx (hb x hs) (hb y hs')
  rw [(aux x hs).1,(aux y hs').1]
  exact congrArg (fun z => 2+3*z) hv

#print axioms conFicha
#print axioms fija
#print axioms descarte
end
end Ratón.Tronco
