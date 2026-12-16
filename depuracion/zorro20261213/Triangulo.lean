/- Tres consultas de reunión con dos relojes. Los índices se comparan
   sólo después de certificar los caminos para el mismo parámetro. -/
import TablaMenor

namespace Triangulo
open Salidas Copa FalloMenor
open TresUnos (trans)
open SaltoTrece (vuelta)

theorem camino {a b : Nat} (i : Nat) (p : iterar i a = b) : Junta a b :=
  ⟨i, 0, p⟩

theorem racha (n a v : Nat) (e : a+1 = 2^n*v) :
    iterar n a + 1 = 3^n*v := by
  induction n generalizing a v with
  | zero => simpa only [iterar, Nat.pow_zero] using e
  | succ n ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at e
    have p : T a+1=2^n*(3*v) := by
      rw [Nat.mul_left_comm, show T a=3*(2^n*v)-1 from paso _ (by omega)]
      omega
    rw [abrir, ih _ _ p, Nat.pow_succ', Nat.mul_assoc, Nat.mul_left_comm (3^n)]

theorem fin {a x : Nat} (e : a+1=4*x+1 ∨ 3*(a+1)=4*x+1) :
    iterar 2 a = x := by
  simp only [iterar]
  rw [paso (x:=a) (a/2) (by omega), paso x (by omega)]

theorem par {a b n v x : Nat} (p : a+1=2^n*v) (q : b+1=2^n*(9*v))
    (e : 3^n*v=4*x+1 ∨ 3*(3^n*v)=4*x+1) :
    iterar (n+2) a=x ∧ iterar (n+2) b=9*x+2 := by
  have u := racha n a v p
  have w := racha n b (9*v) q
  rw [Nat.mul_left_comm] at w
  rw [sumar,sumar]
  exact ⟨fin (by omega), fin (by omega)⟩

theorem caminos {t n v k : Nat} (p : 81*t+44=2^n*v)
    (e : 3^n*v=4*(9*k+2)+1 ∨ 3*(3^n*v)=4*(9*k+2)+1) :
    iterar 2 (9*(8*t+4)+2)=9*(6*t+3)+2 ∧
    iterar (3+(n+2)) (81*(8*t+4)+20)=9*k+2 ∧
    iterar (1+(n+2)) (81*(6*t+3)+20)=81*k+20 := by
  have a : iterar 3 (81*(8*t+4)+20)=81*t+43 := by
    simp only [iterar]
    rw [paso (x:=81*(8*t+4)+20) (324*t+172) (by omega),
        paso (x:=324*t+172) (162*t+86) (by omega), paso (81*t+43) (by omega)]
  have b : iterar 1 (81*(6*t+3)+20)=9*(81*t+43)+8 := by
    exact paso _ (by omega)
  have z := par (a:=81*t+43) (b:=9*(81*t+43)+8) (by omega : 81*t+43+1=2^n*v)
    (by rw [Nat.mul_left_comm]; omega) e
  rw [sumar 3,sumar 1,a,b,show 81*k+20 = 9*(9*k+2)+2 by omega]
  refine ⟨?_, z⟩
  simp only [iterar]
  rw [paso (x:=9*(8*t+4)+2) (36*t+19) (by omega), paso (9*(6*t+3)+2) (by omega)]

theorem tres {t n v k : Nat} (p : 81*t+44=2^n*v)
    (e : 3^n*v=4*(9*k+2)+1 ∨ 3*(3^n*v)=4*(9*k+2)+1) :
    (Bien (8*t+4) → Bien (6*t+3) → Bien k) ∧
    (Bien (6*t+3) → Bien k → Bien (8*t+4)) ∧
    (Bien k → Bien (8*t+4) → Bien (6*t+3)) := by
  obtain ⟨a,b,c⟩ := caminos p e
  have u := camino _ a
  have w := camino _ b
  have z := camino _ c
  exact ⟨fun i j => trans (vuelta w) (trans (vuelta i) (trans u (trans j z))),
         fun j l => trans u (trans j (trans z (trans (vuelta l) (vuelta w)))),
         fun l i => trans (vuelta u) (trans i (trans w (trans l (vuelta z))))⟩

theorem escala {n : Nat} (h : 1≤n) : 36*2^n ≤ 8*(3*3^n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases b : n+1=1
    · rw [b]; decide
    have u := ih (by omega)
    rw [Nat.pow_succ', Nat.pow_succ' (m:=3)]
    omega

theorem escalaCuatro {n : Nat} (h : 4≤n) : 36*2^n ≤ 8*3^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases b : n+1=4
    · rw [b]; decide
    have u := ih (by omega)
    rw [Nat.pow_succ', Nat.pow_succ' (m:=3)]
    omega

theorem menor {t n v k : Nat} (p : 81*t+44=2^n*v)
    (e : (4≤n ∧ 3^n*v=4*(9*k+2)+1) ∨ (1≤n ∧ 3*(3^n*v)=4*(9*k+2)+1)) :
    8*t+4<k ∧ (Antes (9*k+2) → Bien k) := by
  have d : 8*t+4<k := by
    rcases e with ⟨a,b⟩ | ⟨a,b⟩
    · have s := Nat.mul_le_mul_right v (escalaCuatro a)
      simp only [Nat.mul_assoc] at s
      omega
    · have s := Nat.mul_le_mul_right v (escala a)
      simp only [Nat.mul_assoc] at s
      omega
  refine ⟨d, fun h => (tres p ?_).1 (h _ (by omega)) (h _ (by omega))⟩
  omega

theorem sesentaSeis (u : Nat) (h : Antes (9*(81*u+66)+2)) : Bien (81*u+66) :=
  (menor (t:=8*u+6) (v:=324*u+265) (n:=1) (by omega) (Or.inr ⟨by decide, by omega⟩)).2 h

theorem vueltaDos (u : Nat) (h : Antes (9*(128*u+68)+2)) : Bien (128*u+68) := by
  have a := tres (t:=16*u+8) (v:=324*u+173) (n:=2) (k:=81*u+43)
    (by omega) (Or.inl (by omega))
  rw [show 128*u+68=8*(16*u+8)+4 by omega]
  exact a.2.1 (h _ (by omega)) (h _ (by omega))

theorem vueltaTres (u : Nat) (h : Antes (9*(256*u+100)+2)) : Bien (256*u+100) := by
  have a := tres (t:=32*u+12) (v:=324*u+127) (n:=3) (k:=243*u+95)
    (by omega) (Or.inl (by omega))
  rw [show 256*u+100=8*(32*u+12)+4 by omega]
  exact a.2.1 (h _ (by omega)) (h _ (by omega))

#print axioms caminos
#print axioms tres
#print axioms menor
#print axioms sesentaSeis
#print axioms vueltaDos
#print axioms vueltaTres
end Triangulo
