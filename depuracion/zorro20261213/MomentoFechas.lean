/- Una cota individual por fecha y el segundo momento alrededor
   de un centro arbitrario controlan la suma por interpolación. -/
import PesoLlegada
namespace MomentoFechas
open TiempoTecho SumaParidades
variable {h a b w r c u : Nat} {f : Nat → Nat}

def distancia (i c : Nat) := i-c+(c-i)
def momento (f : Nat → Nat) (h c : Nat) :=
  suma (fun i => distancia i c ^ 2 * f i) h

theorem recorte (p : ∀ i, i<h → f i≤a) (u v : Nat) :
    suma (fun i => if u≤i ∧ i<v then f i else 0) h ≤ (min h v-u)*a := by
  induction h with
  | zero => simp [suma]
  | succ h ih =>
    have e := ih fun i b => p i (by omega)
    rw [suma]
    split
    · rename_i t
      rw [show min (h+1) v-u=min h v-u+1 by omega,Nat.succ_mul]
      exact Nat.add_le_add e (p h (by omega))
    exact Nat.le_trans e (Nat.mul_le_mul_right _ (by omega))

theorem separar (p : ∀ i, i<h → f i≤a) (r c : Nat) :
    (r+1)^2*suma f h ≤ (r+1)^2*((2*r+1)*a)+momento f h c := by
  let corto := fun i => if c-r≤i ∧ i<c+r+1 then f i else 0
  have e : suma corto h≤(2*r+1)*a :=
    Nat.le_trans (recorte p _ _) (Nat.mul_le_mul_right _ (by omega))
  have u : (r+1)^2*suma f h≤(r+1)^2*suma corto h+momento f h c := by
    rw [CuadradoAditivo.factor,CuadradoAditivo.factor,momento,← adicion]
    apply comparar
    intro i _
    dsimp [corto]
    split
    · omega
    rw [Nat.mul_zero,Nat.zero_add]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_left
    unfold distancia
    omega
  exact Nat.le_trans u (Nat.add_le_add_right (Nat.mul_le_mul_left _ e) _)

theorem interpolar (p : 0<a) (v : 4*a≤w)
    (u : ∀ r, (r+1)^2*w≤(r+1)^2*((2*r+1)*a)+b) : w^3≤64*a^2*b := by
  let r := w/(4*a)
  have q : r*(4*a)≤w := Nat.div_mul_le_self _ _
  have z : w<(r+1)*(4*a) := by
    rw [Nat.mul_comm (r+1)]
    exact Nat.lt_mul_div_succ w (by omega : 0<4*a)
  have h : 4*((2*r+1)*a)≤3*w := by grind
  have t := u r
  have e := Nat.mul_le_mul_left ((r+1)^2) h
  have d : (r+1)^2*w≤4*b := by grind
  have g := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (Nat.le_of_lt z) 2)
  have m := Nat.mul_le_mul_left (16*a^2) d
  grind

theorem cubo (p : ∀ i, i<h → f i≤a) (c : Nat) :
    (suma f h)^3 ≤ 64*a^2*(suma f h+momento f h c) := by
  by_cases e : suma f h≤4*a
  · have := Nat.mul_le_mul_right (suma f h) (Nat.pow_le_pow_left e 2)
    have := Nat.mul_le_mul_left (64*a^2) (Nat.le_add_right (suma f h) (momento f h c))
    grind
  have g : 0<a := by
    have t := comparar (g:=fun _ => a) p
    rw [constante] at t
    by_cases u : a=0
    · rw [u,Nat.mul_zero] at t; omega
    omega
  exact Nat.le_trans (interpolar g (Nat.le_of_not_ge e) (fun r => separar p r c))
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

end MomentoFechas
#print axioms MomentoFechas.recorte
#print axioms MomentoFechas.separar
#print axioms MomentoFechas.interpolar
#print axioms MomentoFechas.cubo
