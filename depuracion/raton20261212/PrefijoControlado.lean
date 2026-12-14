/- Construcción inversa de longitud y peso exactos, con control de cada prefijo. -/
import RestosMitades

namespace Camaleonas
open Salidas TresUnos PotencialInverso

def Franja (a y C : Nat) :=
  ∀ t, t≤a → 5*peso t y≤2*t ∧ 2*t≤5*peso t y+C

theorem inversa_franja {x a v C : Nat} (hC : 17≤C) (hx : x%3≠0)
    (hp : 5*v+P x≤2*a ∨ v=0) (hm : 2*a≤5*v+C) :
    ∃ y, y%3≠0 ∧ iterar a y=x ∧ peso a y=v ∧ Franja a y C := by
  induction a generalizing x v with
  | zero =>
    refine ⟨x,hx,rfl,show 0=v by omega,?_⟩
    intro t ht
    rw [show t=0 by omega,peso]; omega
  | succ a ih =>
    have paso_atras : ∃ z, z%3≠0 ∧ T z=x ∧ z%2≤v ∧
        (5*(v-z%2)+P z≤2*a ∨ v-z%2=0) ∧ 2*a≤5*(v-z%2)+C := by
      by_cases hb : v=0 ∨ 5*v+15≤2*(a+1)
      · have he : (2*x)%3≠0 := by omega
        have := (previo he).1
        exact ⟨2*x,he,paso x (Or.inl rfl),by omega,by omega,by omega⟩
      obtain ⟨z,hz,ht,he⟩ := (previo hx).2
      exact ⟨z,hz,ht,by omega,by omega,by omega⟩
    obtain ⟨z,hz,ht,hb,hp',hm'⟩ := paso_atras
    obtain ⟨y,hy,he,hw,hf⟩ := ih hz hp' hm'
    refine ⟨y,hy,?_,?_,?_⟩
    · rw [sumar a 1,he]; exact ht
    · rw [siguiente,he,hw]; omega
    · intro t hu
      by_cases hs : t≤a
      · exact hf t hs
      rw [show t=a+1 by omega,siguiente,he,hw]; omega

theorem prefijo_controlado {x a v : Nat} (hx : x%3≠0)
    (hp : 5*v+17≤2*a) :
    ∃ y, y%3≠0 ∧ iterar a y=x ∧ peso a y=v ∧ Franja a y (2*a-5*v) ∧ 3^v*y≤2^a*x := by
  have := (previo hx).1
  obtain ⟨y,hy,he,hw,hf⟩ := inversa_franja (C:=2*a-5*v) (by omega) hx (a:=a) (v:=v)
    (by omega) (by omega)
  have hh := (Dirigir.producto a y).1
  rw [he,hw] at hh
  exact ⟨y,hy,he,hw,hf,hh⟩

#print axioms inversa_franja
#print axioms prefijo_controlado
end Camaleonas
