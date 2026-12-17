/- Ensamblaje finito completo desde los pesos hasta los mínimos.
   Los límites numéricos se expresan sólo con enteros. -/
import MarcaDoble
namespace CaidaDoble
open Salidas PalabrasExcursion AscensoDoble MarcaDoble SeleccionMarcas
open DobleBalota BinomioExcursion MinimosTecho TramosDisjuntos CapasPrefijos
variable {n w k l X M Y h L W q b c j t : Nat}

structure Datos (n w k l X M Y h : Nat) : Prop where
  largo : h=4+n+(12+(2+k))
  grande : 9≤X
  base : 2*2^h≤X
  tope : X<4*2^h
  densidad : 32*n≤39*w+7
  piso : 8*2^(4+n+12)*M≤3^(4+w+12)*X
  cima : 3^(4+w+12)*X≤24*2^(4+n+12)*M
  techo : X≤M
  vuelta : 3^l*(64*M)≤2^k*(Y+1)

theorem indices (d : Datos n w k l X M Y h) :
    Muchos (comunes n w*elegir k l) (Visible M X Y k) := by
  have u := familia n w k l (2^h) 1 (by decide)
  rw [← d.largo] at u
  simp only [Nat.one_mul] at u
  have c (i : Nat) (p : i<2^h ∧ Forma (4+n) (4+w) k l (2^h+i)) :
      2*M<iterar (4+n+12) (2^h+i) ∧ iterar (4+n+12) (2^h+i)<48*M := by
    have := d.base
    have := d.grande
    have := d.tope
    exact alto p.2 (by omega) (by omega) d.piso d.cima
  have a : 2^k≤M := by
    have := d.largo
    have z := Nat.pow_le_pow_right (by decide : 0<2) (by omega : k≤h)
    have := d.base
    have := d.techo
    omega
  refine imagen (f:=fun i => indice (4+n) (2^h+i)) u ?_ ?_
  · intro i p
    obtain ⟨r,s⟩ := c i p
    have := d.base
    exact visible p.2 (by have := Nat.pow_pos (n:=h) (by decide : 0<2); omega)
      (by omega) r s a d.vuelta
  intro i j p r e
  have g := (evento p.2 (c i p).1 (c i p).2).1
  have b := (evento r.2 (c j r).1 (c j r).2).1
  exact Nat.add_left_cancel (distingue p.2 r.2 g b e)

theorem minima (d : Datos n w k l X M Y h)
    (z : 8*(j+c+b)≤elegir n w*elegir k l)
    (y : Y<2^L) (p : M*DemoraDiadica.acumulada L+2*2^L*2^L<M*(b+1))
    (g : 9*(M+1)≤2*2^W) (a : 3^q≤2^W)
    (s : bosque q W 0+(c+1)*borde W<(c+1)*t) :
    Muchos j (fun m => Minimo M m ∧ Y<m ∧ m≤X ∧ ∃ i, i<t+W+2+k ∧ iterar i m<m) := by
  have f := Nat.le_trans z (Nat.mul_le_mul_right _ (cantidad d.densidad))
  rw [Nat.mul_assoc] at f
  have u := Nat.le_of_mul_le_mul_left f (by decide : 0<8)
  exact CaidaMarcas.transferir d.techo (RetornoExcursion.recortar (indices d) u) y p g a s

end CaidaDoble
#print axioms CaidaDoble.indices
#print axioms CaidaDoble.minima
