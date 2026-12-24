import CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas

/- Codex B · R1665 · Avocetas. Los cierres se indican por orden entre los avances de la guía con saldo pendiente. Tras el último avance hay un sitio distinto por cada unidad de saldo. -/
namespace CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (Admite gasto total avanza quietas abren activas cierran rango saldo paso aperturas activacion cierre pausas)
open CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas (anterior cargo balance contiene coste_min tope)

def citas (d x y : ℕ) := (cierran d x y).image fun i=>rango i x y
def codigo (d x y : ℕ) :=
  citas d x y ∪ Ico (rango d x y) (rango d x y+saldo d x y)

theorem crece (u : i≤j) (x y : ℕ) : rango i x y≤rango j x y := by
  apply card_le_card
  exact filter_subset_filter _ (range_mono u)

theorem estricta (a : avanza i x ∧ peso i x<peso i y) (u : i<j) :
    rango i x y<rango j x y := by
  apply lt_of_lt_of_le _ (crece u x y)
  rw [activacion,ite_eq_left a]
  exact Nat.lt_succ_self _

theorem rango_inyectivo (a : avanza i x ∧ peso i x<peso i y)
    (b : avanza j x ∧ peso j x<peso j y) (e : rango i x y=rango j x y) : i=j := by
  rcases lt_trichotomy i j with t|t|t
  · exact (ne_of_lt (estricta a t) e).elim
  · exact t
  exact (ne_of_lt (estricta b t) e.symm).elim

theorem dentro (h : i ∈ citas d x y) : i<rango d x y := by
  obtain ⟨j,t,rfl⟩ := mem_image.mp h
  obtain ⟨u,a,_⟩ := mem_filter.mp t
  exact estricta a (mem_range.mp u)

theorem cantidad (h : Admite d x y) :
    (codigo d x y).card=(abren d x y).card := by
  have dis : Disjoint (citas d x y) (Ico (rango d x y) (rango d x y+saldo d x y)) :=
    disjoint_left.mpr fun _ s t=>(dentro s).not_ge (mem_Ico.mp t).1
  have e : (citas d x y).card=(cierran d x y).card := by
    apply card_image_iff.mpr
    intro i u j v z
    exact rango_inyectivo (mem_filter.mp u).2.1 (mem_filter.mp v).2.1 z
  rw [codigo,card_union_of_disjoint dis,e,Nat.card_Ico,Nat.add_sub_cancel_left]
  exact balance h

theorem lee (t : i<d) (u : avanza i x ∧ peso i x<peso i y) :
    rango i x y ∈ codigo d x y ↔ ¬avanza i y := by
  constructor
  · intro h
    rcases mem_union.mp h with a|a
    · obtain ⟨j,v,g⟩ := mem_image.mp a
      obtain ⟨_,b,q⟩ := mem_filter.mp v
      rw [rango_inyectivo u b g.symm]
      exact q
    exact ((estricta u t).not_ge (mem_Ico.mp a).1).elim
  intro a
  exact mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_filter.mpr
    ⟨mem_range.mpr t,u,a⟩,rfl⟩))

end CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo
#print axioms CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo.crece
#print axioms CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo.estricta
#print axioms CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo.rango_inyectivo
#print axioms CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo.dentro
#print axioms CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo.cantidad
#print axioms CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo.lee
