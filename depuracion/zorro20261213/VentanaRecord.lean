/- A suficiente altura, las comparaciones con visitas recientes
   tienen el signo de la ganancia de la palabra intermedia. -/
import EnsayosRecord
namespace VentanaRecord
open Salidas PalabrasExcursion EsperaMarcas PrimeraMarca
variable {x l i n d : Nat}

theorem crece (g : 0<x) (a : 2^l<3^cuenta l x) : x<iterar l x := by
  exact Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right a g)
      (CapasPrefijos.multiplicador l x))

theorem sinIgualdad (g : 0<l) (w : Nat) : 2^l≠3^w := by
  have a : 2^l%2=0 := by
    cases l with
    | zero => omega
    | succ j => rw [Nat.pow_succ]; omega
  have b : 3^w%2=1 := by rw [Nat.pow_mod]; simp
  omega

theorem decrece (a : 3^cuenta l x<2^l) (b : 4^l≤iterar l x) :
    iterar l x<x := by
  apply Nat.lt_of_not_ge
  intro p
  have t := Nat.lt_of_lt_of_le (RetornoExcursion.final l x)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right p (2^l)))
  have u := Nat.mul_le_mul_right (iterar l x+2^l) (show 3^cuenta l x+1≤2^l by omega)
  rw [show (4:Nat)=2*2 by decide,Nat.mul_pow] at b
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add (2^l)] at u
  exact Nat.not_lt_of_ge u (Nat.add_lt_add_of_lt_of_le t
    (Nat.le_trans b (Nat.le_add_right _ _)))

theorem ventana (g : 0<x) (u : 0<l) (h : l≤d) (b : 4^d≤iterar l x) :
    x<iterar l x ↔ 2^l<3^cuenta l x := by
  refine ⟨fun t => Nat.lt_of_not_ge fun v => ?_,crece g⟩
  have a := sinIgualdad u (cuenta l x)
  have r := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<4) h) b
  have := decrece (by omega : 3^cuenta l x<2^l) r
  omega

theorem criterio :
    Fecha (24*n+16) x n i ↔ iterar (i+2) x=27*n+20 ∧
      ∀ j, j<i → ∀ k, iterar (j+2) x=27*k+20 → iterar (j+2) x<iterar (i+2) x := by
  have t (j : Nat) : iterar (j+2) x=T (T (iterar j x)) := by rw [sumar]; rfl
  constructor
  · rintro ⟨a,b⟩
    have e := (t i).trans a.2
    refine ⟨e,?_⟩
    intro j u k v
    have z : ¬24*n+16<24*k+17 :=
      fun l => b j u k ⟨l,(t j).symm.trans v⟩
    omega
  rintro ⟨a,b⟩
  refine ⟨⟨by omega,(t i).symm.trans a⟩,?_⟩
  intro j u k p
  have v := (t j).trans p.2
  have := b j u k v
  have := p.1
  omega

end VentanaRecord
#print axioms VentanaRecord.crece
#print axioms VentanaRecord.decrece
#print axioms VentanaRecord.ventana
#print axioms VentanaRecord.criterio
