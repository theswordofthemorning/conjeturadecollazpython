/- Primeras marcas con altura ajustada y sin repunte sobre la marca. -/
import BloqueRegreso
namespace MarcaAcotada
open Salidas PalabrasExcursion AscensoDoble MarcaDoble SeleccionMarcas
open DobleBalota BalotaRegreso PrefijoRegreso BloqueRegreso
variable {n w k l X M Y h : Nat}

def Acotada (M X Y k a : Nat) := Visible M X Y k a ∧
    2*M<36*a+26 ∧ 24*a+17<16*M ∧
    ∀ j, 0<j → j≤k → iterar j (27*a+20)<27*a+20

theorem indices (d : CaidaDoble.Datos n w k l X M Y h) :
    Muchos (comunes n w*buenas k l) (Acotada M X Y k) := by
  have u := BloqueRegreso.familia n w k l (2^h) 1 (by decide)
  rw [← d.largo] at u
  simp only [Nat.one_mul] at u
  have f := d.largo
  have g := d.base
  have v := d.techo
  have r := d.tope
  have y := Nat.pow_pos (n:=h) (by decide : 0<2)
  have a : 3*2^k≤M := by
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : k+2≤h)
    rw [Nat.pow_add] at b
    omega
  have c (i : Nat) (p : i<2^h ∧ FormaAcotada (4+n) (4+w) k l (2^h+i)) :
      2*M<iterar (4+n+12) (2^h+i) ∧ iterar (4+n+12) (2^h+i)<24*M := by
    have b := extremo (h:=h+1) p.2.1 (by omega) (by rw [Nat.pow_succ]; omega)
    rw [Nat.pow_succ] at b
    exact ⟨(alto p.2.1 (by omega) (by omega) d.piso d.cima).1,
      altura p.2.1 (by omega) d.cima⟩
  refine imagen (f:=fun i => indice (4+n) (2^h+i)) u ?_ ?_
  · intro i p
    obtain ⟨b,t⟩ := c i p
    obtain ⟨m,_,z⟩ := evento p.2.1 b (by omega)
    have e := p.2.2
    rw [z] at e
    refine ⟨visible p.2.1 (by omega) (by omega) b (by omega) (by omega) d.vuelta,
      by omega,by omega,?_⟩
    intro j q s
    exact bajo e (by omega) q s
  intro i j p q e
  obtain ⟨b,t⟩ := c i p
  obtain ⟨b',t'⟩ := c j q
  have x := (evento p.2.1 b (by omega)).1
  have z := (evento q.2.1 b' (by omega)).1
  exact Nat.add_left_cancel (distingue p.2.1 q.2.1 x z e)

end MarcaAcotada
#print axioms MarcaAcotada.indices
