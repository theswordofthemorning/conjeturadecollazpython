import PalabrasBarrera

/- Probar por los tamaños de dos filas contiguas si hay una
   primera caída en esa fecha. No hace falta enumerar los orígenes. -/
namespace Regresos
open Finset Salidas
open scoped Classical
variable {h j k : ℕ} {d : ℕ → ℕ}

theorem activa (hj : j+1≤h) :
    j+1 ∈ fechas h d ↔ arbol d (j+1) 0 0 < 2*arbol d j 0 0 := by
  have sub : vivos h (j+1) d ⊆ vivos h j d := by
    intro x hx
    obtain ⟨e,f⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨e,fun i hi => f i (by omega)⟩
  have eq : (vivos h (j+1) d).card < (vivos h j d).card ↔
      arbol d (j+1) 0 0 < 2*arbol d j 0 0 := by
    rw [recuento hj,recuento (by omega : j≤h),
        show h-j=h-(j+1)+1 by omega, pow_succ,
        ←mul_assoc,mul_comm _ 2,←mul_assoc 2,
        Nat.mul_lt_mul_right (Nat.pow_pos (by decide))]
  rw [←eq]
  constructor
  · intro p
    obtain ⟨_,x,hx,g,hg⟩ := mem_filter.mp p
    apply card_lt_card
    apply (ssubset_iff_of_subset sub).mpr
    exact ⟨x,mem_filter.mpr ⟨mem_range.mpr hx,fun i hi => hg i (by omega)⟩,
      fun he => (mem_filter.mp he).2 _ (le_refl _) g⟩
  · intro e
    obtain ⟨x,hx,hn⟩ := (ssubset_iff_of_subset sub).mp
      (show vivos h (j+1) d ⊂ vivos h j d from
        ⟨sub,fun p => Nat.not_lt_of_le (card_le_card p) e⟩)
    obtain ⟨hy,hg⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),x,mem_range.mp hy,?_,
      fun i hi => hg _ (by omega)⟩
    by_contra g
    apply hn
    refine mem_filter.mpr ⟨hy,?_⟩
    intro i hi
    rcases show i≤j ∨ i=j+1 by omega with p|rfl
    · exact hg i p
    · exact g

def filas (h : ℕ) (d : ℕ → ℕ) :=
  (range (h+1)).filter (fun j => arbol d j 0 0 < 2*arbol d (j-1) 0 0 ∧ 0<j)

theorem exactas (h : ℕ) (hd : 0<d 0) : fechas h d = filas h d := by
  ext j
  cases j with
  | zero =>
    have g : 0 ∉ fechas h d := fun e => (Nat.not_le_of_gt hd) (fuente e).1
    simp [g,filas]
  | succ j =>
    by_cases hj : j+1≤h
    · rw [activa hj]
      simp only [filas,mem_filter,mem_range,Nat.add_sub_cancel,Nat.succ_pos,and_true]
      omega
    have g : j+1 ∉ fechas h d := fun e => hj (fuente e).2
    have e : ¬j+1<h+1 := by omega
    simp [g,filas,e]

/-- Cada fila de los presupuestos se genera con dos magnitudes
    calculables en el triángulo de pesos. -/
theorem presupuesto (D : ℕ → ℕ → ℕ) (K C : ℕ → ℕ) (H : ℕ)
    (hd : ∀ h≤H, ∀ j, 0<D h j)
    (hk : ∀ h≤H, h≤K h)
    (ht : ∀ h≤H, ∀ j∈filas h (D h), K (h-D h j)+j≤K h)
    (hc : ∀ h≤H, min (2^h)
      (arbol (D h) h 0 0 + ∑ j∈filas h (D h), C (h-D h j)) ≤ C h)
    (h : ℕ) (hh : h≤H) (k : ℕ) (g : K h≤k) : (imagen h k).card ≤ C h := by
  refine tabla D K C H (fun h hh j _ => hd h hh j) hk ?_ ?_ h hh k g
  · intro a ha
    rw [exactas a (hd a ha 0)]
    exact ht a ha
  · intro a ha
    rw [buenas,exactas a (hd a ha 0)]
    exact min_le_iff.mp (hc a ha)

/-- Sirve para visitas separadas por excursiones y para cualquier conjunto
    de entradas que no se reúnen dos a dos en el plazo fijado. -/
theorem sitios {S : Finset ℕ} (hs : ∀ x∈S, x<2^h)
    (hi : Set.InjOn (iterar k) ↑S) : S.card≤(imagen h k).card := by
  rw [←card_image_of_injOn hi]
  exact card_le_card (image_mono _ (show S ⊆ range (2^h) from fun _ hx => mem_range.mpr (hs _ hx)))

theorem orbita (n : ℕ) (hi : Function.Injective (fun i => iterar i n))
    (A : Finset ℕ) (ha : ∀ i∈A, iterar i n < 2^h) (k : ℕ) :
    A.card ≤ (imagen h k).card := by
  apply card_le_card_of_injOn (fun i => iterar k (iterar i n))
  · intro i e
    exact mem_image.mpr ⟨iterar i n,mem_range.mpr (ha i e),rfl⟩
  · intro i _ j _ he
    dsimp only at he
    rw [←sumar,←sumar] at he
    exact Nat.add_right_cancel (hi he)

#print axioms exactas
#print axioms presupuesto
#print axioms sitios
#print axioms orbita
end Regresos
