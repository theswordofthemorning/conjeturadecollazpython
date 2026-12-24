import CodexBAvocetasLaPrimeraAlturaQueNoCierra

/- Codex B · R896 · Avocetas. Si se conoce el bit después de cada sustitución salvo en un conjunto, el coste de componer dos sustituciones se acota sumando los tamaños de los conjuntos. -/
namespace CodexBAvocetasElPrecioDeCambiarUnBit
open Finset
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par Fase Piso)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {w D x y z n e k j H : ℕ} {f g : Fila} {S A B C : Finset ℕ}

def dif (S : Finset ℕ) (f g : Fila) := S.filter fun x=>f x≠g x

def toma (S : Finset ℕ) (a : ℕ → ℕ) (A : Finset ℕ) := S.filter fun x=>a x∈A

theorem dos (p : S⊆A∪B) : S.card≤A.card+B.card :=
  (card_le_card p).trans (card_union_le A B)

theorem tres (p : S⊆A∪B∪C) : S.card≤A.card+B.card+C.card :=
  (dos p).trans (Nat.add_le_add_right (card_union_le _ _) _)

theorem triangulo (S : Finset ℕ) (f g h : Fila) :
    (dif S f h).card≤(dif S f g).card+(dif S g h).card := by
  apply dos
  intro x a
  obtain ⟨s,p⟩ := mem_filter.mp a
  by_cases t : f x=g x
  · exact mem_union_right _ (mem_filter.mpr ⟨s,fun q=>p (t.trans q)⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨s,t⟩)

theorem tres_copias {a : ℕ → ℕ}
    (p : ∀ x∈S, x<3*D) (h : ∀ x∈S, ∀ y∈S, a x=a y → x≡y [MOD D])
    (t : ∀ x∈S, a x∈A) : S.card≤3*A.card := by
  have r : S.card≤((range 3) ×ˢ A).card := by
    apply card_le_card_of_injOn (fun x=>(x/D,a x))
    · intro x u
      have c := p x u
      exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0<D)).mpr c),t x u⟩
    intro x u y v b
    have e : x/D=y/D := congrArg Prod.fst b
    have m : x%D=y%D := h x u y v (congrArg Prod.snd b)
    have g := Nat.div_add_mod x D
    rw [e,m,Nat.div_add_mod] at g
    exact g.symm
  rwa [card_product,card_range] at r

theorem inyecta {a : ℕ → ℕ}
    (h : ∀ x∈S, ∀ y∈S, a x=a y → x=y) (t : ∀ x∈S, a x∈A) :
    S.card≤A.card :=
  card_le_card_of_injOn a (fun x u=>t x u) (fun x u y v=>h x u y v)

theorem dos_potencias (w k : ℕ) : Nat.Coprime (3^w) (2^k) :=
  ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _

end CodexBAvocetasElPrecioDeCambiarUnBit
#print axioms CodexBAvocetasElPrecioDeCambiarUnBit.dos
#print axioms CodexBAvocetasElPrecioDeCambiarUnBit.tres
#print axioms CodexBAvocetasElPrecioDeCambiarUnBit.triangulo
#print axioms CodexBAvocetasElPrecioDeCambiarUnBit.tres_copias
#print axioms CodexBAvocetasElPrecioDeCambiarUnBit.inyecta
#print axioms CodexBAvocetasElPrecioDeCambiarUnBit.dos_potencias
