/- Cotas uniformes en todos los lados de índice menor que 2^(h+1).
   Se distingue la fecha del contacto de la del regreso. -/
import EscalaTotal
namespace PlazoTotal
open RegresoTotal TramoGeneral ComponenteTerminal RelojTotal
open RetornoElegido EscalaTotal

variable {l a p j r b u q h H t : Nat}

theorem potencia (k : 0<u) (e : u%3=0) (s : h+q≤r) :
    2^q*3*2^h≤2^r*u := by
  rw [Nat.mul_comm _ (2^h),← Nat.mul_assoc,← Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) s) (by omega)

theorem identidad (g : Inicio l a p) (e : a+1=2^r*u) :
    2^(2*p+r)*u=9*l+2+4^p := by
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_assoc,← e,Nat.mul_add,Nat.mul_one,g.2.2]

theorem cota (w : Admite (2^(h+1)) (9*l+2)) (g : Inicio l a p)
    (o : u%2=1) (e : a+1=2^r*u) :
    2*p+r≤h+5 ∧ (h+4≤2*p+r → ∃ n, n<2^(h+1) ∧ 9*l+2=81*n+20) := by
  have i := identidad g e
  have z := TerminalesHuella.tres (n:=r) (u:=u) (by have := g.2.1;omega)
  have y := Nat.two_pow_pos h
  have d : 4^p≤16 := Nat.pow_le_pow_right (by decide) g.1
  obtain ⟨n,k,c⟩ := w
  rw [Nat.pow_succ] at k
  constructor
  · apply Nat.le_of_not_gt
    intro bad
    have v := potencia (by omega) z (h:=h) (q:=6) (by omega : h+6≤2*p+r)
    rcases c with c|c <;> omega
  intro f
  have v := potencia (by omega) z f
  rcases c with c|c
  · omega
  exact ⟨n,by rw [Nat.pow_succ];omega,c⟩

theorem excepcion {n : Nat} (k : n<2^(h+1)) (d : p≤2) (o : u%2=1) (z : u%3=0)
    (i : 2^q*u=81*n+20+4^p)
    (borde : (13≤h ∧ h≤14 ∧ h+4≤q ∧ q≤h+5) ∨
      ((15≤h ∧ h≤19 ∨ 30≤h ∧ h≤34) ∧ q=h+5)) :
    (q=21 ∨ q=39) ∧ p=1 ∧ u=3 := by
  have r : 4^p=1 ∨ 4^p=4 ∨ 4^p=16 := by
    rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl <;> decide
  rw [Nat.pow_succ] at k
  rcases borde with a|⟨m,y⟩
  · have v : 2^q≥2^(h+4) := Nat.pow_le_pow_right (by decide) (by omega)
    have x := Nat.mul_le_mul_right u v
    rw [Nat.pow_add,Nat.mul_comm (2^h),Nat.mul_assoc] at x
    have y : u<11 := by
      apply Nat.lt_of_not_ge
      intro b
      have w := Nat.mul_le_mul_left (2^h) b
      omega
    rcases (show q=17 ∨ q=18 ∨ q=19 by omega) with rfl|rfl|rfl <;> omega
  have v : u=3 := by
    rw [y,Nat.pow_add,Nat.mul_comm (2^h),Nat.mul_assoc] at i
    by_cases a : 6≤u
    · have := Nat.mul_le_mul_left (2^h) a
      omega
    omega
  subst u
  have ql : q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 ∨ q=35 ∨ q=36 ∨ q=37 ∨ q=38 ∨ q=39 := by omega
  clear y m k r o z
  rcases ql with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl <;> omega

end PlazoTotal
#print axioms PlazoTotal.cota
#print axioms PlazoTotal.excepcion
