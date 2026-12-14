/- Cota local de abundancia por construcción. No se requiere la llegada del centro. -/
import UmbralExtensiones

namespace Extensiones
open Salidas TresUnos Dirigir

theorem construir {h p q x y g r : Nat}
    (hg : q+peso h y=g+(p+peso h x))
    (hd : Cerca (2^r) (3^g) (iterar h x) (iterar h y)) :
    Extension (4*g+6*r+4) h x y (3^p) (3^q) := by
  have ho : 3^(p+peso h x)%2=1 := by rw [Nat.pow_mod]; simp
  obtain ⟨l,w,hl,hw,ht⟩ := dirigir _ _ _ _ _ ho hd
  refine ⟨l,w,hl,hw,fun t => ?_⟩
  rw [sumar,sumar h l (y+_),trasladar,trasladar,←Nat.mul_assoc (3^(peso h x)),
      ←Nat.mul_assoc (3^(peso h y)),←Nat.pow_add,←Nat.pow_add,Nat.add_comm (peso h x),
      Nat.add_comm (peso h y),hg,Nat.pow_add 3 g]
  exact ht t

theorem suficiente {a p q x y g r : Nat}
    (hg : q+peso (128*a) y=g+(p+peso (128*a) x))
    (hd : Cerca (2^r) (3^g) (iterar (128*a) x) (iterar (128*a) y))
    (hl : 4*g+6*r+4<a) :
    2^(127*a)<tras (128*a) (128*a) p q x y := by
  obtain ⟨l,w,hu,hw,he⟩ := construir hg hd
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : 127*a<128*a-l))
    (cubrir (by omega) hw he)

#print axioms construir
#print axioms suficiente
end Extensiones
