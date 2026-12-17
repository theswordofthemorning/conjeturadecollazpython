/- Un mínimo bajo un techo grande debe tardar en bajar o sobrepasar
   ese techo antes de la fecha que corresponde a su propia escala. -/
import MaximoPrefijos
namespace MinimosPequenos
open Salidas PalabrasExcursion DemoraDiadica MaximoPrefijos MinimosTecho
open TiempoTecho SumaParidades
variable {M h x k : Nat}

theorem aporta (p : Minimo M x) (v : x<2^h) :
    1≤cuentaLenta h x+cruza M (2*2^h) h x := by
  have a := p.1
  by_cases g : Tarda h x
  · unfold cuentaLenta
    rw [if_pos ⟨by omega,g⟩]
    omega
  have b : ∃ i, i≤h ∧ iterar i x<x := by
    apply Classical.byContradiction
    intro r
    exact g (fun i t => Nat.le_of_not_lt (fun e => r ⟨i,t,e⟩))
  obtain ⟨i,y,u⟩ := b
  obtain ⟨j,z,t⟩ := excursion p u
  rw [evento v ⟨j,by omega,t⟩]
  omega

theorem cantidad (p : Muchos k (fun x => Minimo M x ∧ x<2^h)) :
    M*k≤M*acumulada h+2*2^h*2^h := by
  obtain ⟨f,a,b⟩ := p
  let F (x : Nat) := cuentaLenta h x+cruza M (2*2^h) h x
  have w := inferior (l:=k) (fun i => F (f i)) 1 (fun i v => aporta (a i v).1 (a i v).2)
  rw [Nat.mul_one] at w
  have d := inyectiva F (g:=f) (l:=k) (n:=2^h)
    (fun i v => (a i v).2) (fun i j v u t => by have := b i j (by omega) u t; omega)
  have z := Nat.le_trans w d
  unfold F at z
  rw [adicion] at z
  have u := capas (Nat.le_refl h)
  rw [Nat.pow_succ,Nat.mul_two,CapasPrefijos.partir] at u
  have v : k≤acumulada h+suma (cruza M (2*2^h) h) (2^h) := by omega
  have y := Nat.mul_le_mul_left M v
  rw [Nat.mul_add] at y
  exact Nat.le_trans y (Nat.add_le_add_left (MaximoPrefijos.cantidad _ _ _) _)

end MinimosPequenos
#print axioms MinimosPequenos.aporta
#print axioms MinimosPequenos.cantidad
