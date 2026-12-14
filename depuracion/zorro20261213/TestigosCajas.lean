/- Clases enteras que alcanzan las cuatro esquinas. -/
import Vigentes
namespace TestigosCajas
open Salidas Reinicios

def distancia (x y : Nat) := (x-y)+(y-x)
def pared (x y p q : Nat) : Nat :=
  distancia (3^(q-p)*x) (3^(p-q)*y)

theorem igual (x y p q a : Nat) :
    pared (x+3^p*a) (y+3^q*a) p q = pared x y p q := by
  have h : 3^(q-p)*(3^p*a) = 3^(p-q)*(3^q*a) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
        show q-p+p = p-q+q by omega]
  unfold pared distancia
  rw [Nat.mul_add,Nat.mul_add,h]
  omega

def prefijo (K C i n : Nat) : Bool :=
  let p := peso i n
  let q := peso i (n+1)
  let c := pared (iterar i n) (iterar i (n+1)) p q
  distancia p q ≤ K && c ≤ C && 2^i ≤ 3^p && (i == 0 || p != q || c > 1)

def hasta (K C n : Nat) : Nat → Bool
  | 0 => true
  | i+1 => prefijo K C i n && hasta K C n i

theorem lee {K C n h} (a : hasta K C n h = true) :
    ∀ i<h, prefijo K C i n = true := by
  induction h with
  | zero => intro i hi; omega
  | succ h ih =>
    simp only [hasta,Bool.and_eq_true] at a
    intro i hi
    by_cases e : i=h
    · exact e.symm ▸ a.1
    · exact ih a.2 i (by omega)

theorem alza (K C i h n t : Nat) (hi : i ≤ h) :
    prefijo K C i (n+2^h*t) = prefijo K C i n := by
  let a := 2^(h-i)*t
  have e : 2^h*t = 2^i*a := by
    unfold a
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hi]
  rw [e]
  simp only [prefijo]
  rw [show n+2^i*a+1 = n+1+2^i*a by omega, (alzar i n a).1, (alzar i n a).2,
      (alzar i (n+1) a).1, (alzar i (n+1) a).2, igual]

def Testigo (K C h s d n : Nat) : Prop :=
  libre h n (n+1) = true ∧ peso h n = s ∧ peso h (n+1) = s ∧
  distancia (iterar h n) (iterar h (n+1)) = d ∧
  (∀ i<h, prefijo K C i n = true) ∧ (∀ i≤h, n ≤ iterar i n)

theorem clase_entera {K C h s d n : Nat}
    (a : libre h n (n+1) = true ∧ peso h n = s ∧ peso h (n+1) = s ∧
      distancia (iterar h n) (iterar h (n+1)) = d ∧
      hasta K C n h = true ∧ 2^h ≤ 3^s) (t : Nat) :
    Testigo K C h s d (n+2^h*t) := by
  obtain ⟨hl,hp,hq,hd,hc,hu⟩ := a
  have todos : ∀ i<h, prefijo K C i (n+2^h*t) = true := by
    intro i hi
    rw [alza K C i h n t (by omega)]
    exact lee hc i hi
  have e : n+2^h*t+1 = n+1+2^h*t := by omega
  refine ⟨?_, (alzar h n t).2.trans hp, ?_, ?_, todos, ?_⟩
  · rw [e,alzar_libre,hl]
  · rw [e,(alzar h (n+1) t).2,hq]
  · rw [e,(alzar h n t).1,(alzar h (n+1) t).1,hp,hq]
    unfold distancia at *
    omega
  · intro i hi
    have r : 2^i ≤ 3^peso i (n+2^h*t) := by
      by_cases u : i=h
      · rw [u,(alzar h n t).2,hp]
        exact hu
      · have ht := todos i (by omega)
        simp only [prefijo,Bool.and_eq_true,decide_eq_true_eq] at ht
        exact ht.1.2
    exact Nat.le_of_mul_le_mul_left
      (Nat.le_trans (Nat.mul_le_mul_right (n+2^h*t) r) (Vigentes.pendiente i (n+2^h*t))) (Nat.pow_pos (by decide))

theorem retorno (t : Nat) :
    Testigo 7 3563 60 40 1 (959084733073588219+2^60*t) := by
  apply clase_entera
  decide +kernel

theorem siete (t : Nat) :
    Testigo 7 53207 90 60 0 (142534660967186734317043707+2^90*t) := by
  apply clase_entera
  decide +kernel

theorem ocho (t : Nat) :
    Testigo 8 43649 72 49 0 (4258911525195158126587+2^72*t) := by
  apply clase_entera
  decide +kernel

theorem nueve (t : Nat) :
    Testigo 9 40445 76 52 0 (23406284542013511565307+2^76*t) := by
  apply clase_entera
  decide +kernel

#print axioms clase_entera
#print axioms retorno
#print axioms siete
#print axioms ocho
#print axioms nueve
end TestigosCajas
