/- Bloques de una lectura de la primera hoja. Se comprueban las cuentas
   enteras, la gramática sin (VD)P y los márgenes de la franja. -/
namespace CuatroNovenos

theorem vertical (z : Nat) (h : z%4=1) (c : (3*((z+1)/2))%4=3) :
    z%8=1 ∧ ((3*z+1)/4)%2=1 ∧ 8*((3*z+1)/4)+1=3*(2*z+1) := by omega

theorem anterior (a y : Nat) (h : 3*a+1=2*y ∨ 3*a+1=2*(3*y+2)) :
    3*(a+1)=2*(y+1) ∨ a+1=2*(y+1) := by omega

theorem escala (p A t : Nat) (r : A<162*p) (b : t≤p) :
    16*2*(A+t) < 33*3*(54*p+12) := by omega

theorem fracciones :
    1000^11 < 2^20 * 284^11 ∧
    3^20 * 1000^11 < 4^20 * 593^11 ∧
    3^20 * 1000^11 < 8^20 * 169^11 ∧
    3^20 * 1000^11 < 2^20 * 2091^11 ∧
    2^20 * 2^11 < 3^20 ∧
    1000000 < 512*((1000-284)*(1000-169)-593*1000) ∧
    8*(284+2091)=19*1000 ∧
    99^2 < 10*32^2 ∧
    10*512*2*4*2 < 3*2^15 := by decide +kernel

-- La suma de pesos de todas las palabras de longitud a lo sumo l
-- se separa según se permita o no P como letra inicial.
-- Un cierre vacío vale 1. Los pesos se mayoran en milésimas.
def libres : Nat → Nat × Nat
  | 0 => (1,1)
  | n+1 =>
    let (a, b) := libres n
    let t := 1000^(n+1) + 593*a + 169*b
    (t+284*a, t)

theorem gramatica (n : Nat) :
    (libres n).1 ≤ 512*1000^n ∧ 1000*(libres n).2 ≤ 716*512*1000^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [libres,Nat.pow_succ]
    dsimp
    omega

theorem potencias :
    19^500 < 8^500 * 2^624 ∧ 3^89 < 2^142 ∧
    2^112*3^60 < 2^208 ∧ 4097 ≤ 2^13 ∧
    3^23 > 2^36 ∧ 3^26 > 2*2^40 := by decide +kernel

theorem presupuesto (h E : Nat) (t : 200000≤h) (e : 9*E≤4*h) :
    500*(15+E+162) + 624*E < 500*h ∧ 220+E≤h := by omega

theorem cubiertos (B C W m : Nat) (b : 4*m≤B)
    (c : 2*C≤B+2*W) (w : W≤m) : C+m≤B := by omega

#print axioms vertical
#print axioms anterior
#print axioms escala
#print axioms fracciones
#print axioms gramatica
#print axioms potencias
#print axioms presupuesto
#print axioms cubiertos
end CuatroNovenos
