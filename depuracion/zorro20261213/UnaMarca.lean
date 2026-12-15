/- Gatas y Ratón. Cierre módulo 81 antes de la primera entrada en
   (0,2,59). Se admite cualquier número de retornos anteriores. -/
import UnaDatos
namespace Franjas.Una
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def resto81 (t a : Nat) := (41*(3^a*t+a))%81

-- La resta natural en indice se trunca. Un índice entero negativo
-- impondría al lado derecho al menos nueve veces el suelo izquierdo.
def fuera (z c a : Nat) : Bool := z == 0 && c%2 == 1 && a == 0

theorem dentroPaso {n x y p q z c : Nat} (f : Figura z c x y p q)
    (m : Marco n (T x) (T y)) : fuera z c (x%2) = false := by
  apply Bool.eq_false_iff.mpr
  intro r
  simp only [fuera,Bool.and_eq_true,beq_iff_eq] at r
  rw [r.1.1] at f
  simp [Figura] at f
  unfold Marco T at m
  split at m <;> split at m <;> omega

def comprueba81 (w : Casilla) (a : Nat) : Bool :=
  let z := indice w.z w.c a
  let c := distancia w.z w.c a
  let t := resto81 w.t a
  let r := mover z a w.r
  (fuera w.z w.c a || tapa z c r) ||
    (z == 0 && c == 2 && t == 59 && r.2 ≤ 532 && 8 ≤ w.pasos+1) ||
    filas.any fun v => abarca v z c t r (w.pasos+1)

def admisible81 (w : Casilla) : Bool :=
  w.z ≤ 4 && 0 < w.c &&
  (w.z != 0 || w.c != 2 || w.t != 59) && comprueba81 w 0 && comprueba81 w 1

set_option maxHeartbeats 80000000 in
theorem cobertura81 : filas.all admisible81 = true := by decide +kernel

theorem primeraCasilla81 : filas.any (fun w => abarca w 2 4 44 (1140,1141) 0) = true :=
  by decide +kernel

theorem mod81 (x : Nat) : T x % 81 = resto81 (x%81) (x%2) := by
  rcases marcha x with ⟨e,h⟩|⟨e,h⟩ <;>
    simp only [resto81,e,Nat.pow_zero,Nat.pow_one,Nat.one_mul] <;> omega

def Marca81 (x y p q : Nat) := q=p+1 ∧ y=3*x+2 ∧ x%81=59

def Sitio81 (w : Casilla) (n x y p q : Nat) :=
  w ∈ filas ∧ Figura w.z w.c x y p q ∧ x%81=w.t ∧ Dentro n x w.r

theorem ubicar81 {z c t k n x y p q : Nat} {r : Banda}
    (a : filas.any (fun w => abarca w z c t r k) = true)
    (f : Figura z c x y p q) (b : x%81=t) (d : Dentro n x r) :
    ∃ w, Sitio81 w n x y p q ∧ w.pasos ≤ k := by
  simp only [List.any_eq_true, abarca,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  obtain ⟨w,hw,⟨⟨⟨⟨⟨hz,hc⟩,ht⟩,l⟩,u⟩,hk⟩⟩ := a
  exact ⟨w,⟨hw,by rw [hz,hc]; exact f, b.trans ht.symm,
    Nat.le_trans (Nat.mul_le_mul_right n l) d.1,
    Nat.le_trans d.2 (Nat.mul_le_mul_right n u)⟩,hk⟩

theorem pasoCasilla81 {w : Casilla} {n x y p q h : Nat} (hn : 500 ≤ n)
    (e : Sitio81 w n x y p q) (l : Llega n x y p q (h+1)) :
    ¬Marca81 x y p q ∧
    ((Marca81 (T x) (T y) (p+x%2) (q+y%2) ∧ 500*T x ≤ 532*n ∧ 8 ≤ w.pasos+1) ∨
     ∃ v, Sitio81 v n (T x) (T y) (p+x%2) (q+y%2) ∧ v.pasos ≤ w.pasos+1) := by
  obtain ⟨hw,f,b,d⟩ := e
  have a := List.all_eq_true.mp cobertura81 w hw
  simp only [admisible81,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨hz,hc⟩,nm⟩,a0⟩,a1⟩ := a
  have m : Marco n (T x) (T y) := l.1 1 (by omega)
  have f' := (forma hz hc f (marcha x) (marcha y) m).1
  have d' := cubre hn f' (marcha x) m d
  have a' : comprueba81 w (x%2) := by
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> assumption
  have b' : T x % 81 = resto81 w.t (x%2) := by rw [mod81,b]
  refine ⟨?_,?_⟩
  · unfold Marca81; unfold Figura at f
    split at f <;> omega
  · simp only [comprueba81,dentroPaso f m,Bool.false_or,Bool.or_eq_true] at a'
    rcases a' with (g|g)|g
    · exact (imposible hn (sellar hn f' d' g) (avanza l)).elim
    · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
      obtain ⟨⟨⟨⟨ez,ec⟩,et⟩,u⟩,k⟩ := g
      rw [ez,ec] at f'
      simp only [Figura, ↓reduceIte] at f'
      exact .inl ⟨⟨f'.1,f'.2,b'.trans et⟩,Nat.le_trans d'.2 (Nat.mul_le_mul_right n u),k⟩
    · exact .inr (ubicar81 g f' b' d')

theorem entrada81 {n : Nat} (e : n%2097152=1989627) :
    ∃ w, En n 21 (Sitio81 w n) ∧ w.pasos ≤ 0 := by
  let t := n/2097152
  have hn : 1989627+2^21*t=n := by
    have a := Nat.mod_add_div n 2097152
    rw [e] at a
    exact a
  obtain ⟨x,p⟩ := alzar 21 1989627 t
  obtain ⟨y,q⟩ := alzar 21 1989628 t
  rw [hn, show iterar 21 1989627=4537745 by decide +kernel,
        show peso 21 1989627=14 by decide +kernel] at x
  rw [hn, show peso 21 1989627=14 by decide +kernel] at p
  rw [show 1989628+2^21*t=n+1 by omega,
        show iterar 21 1989628=1512583 by decide +kernel,
        show peso 21 1989628=13 by decide +kernel] at y
  rw [show 1989628+2^21*t=n+1 by omega,show peso 21 1989628=13 by decide +kernel] at q
  exact ubicar81 primeraCasilla81 (by simp [Figura,p,q,x,y]; omega) (by omega)
      (by unfold Dentro; dsimp; omega)

theorem desplazar81 {n h : Nat} (l : Llega n n (n+1) 0 0 h) (k : Nat) (b : k≤h) :
    En n k (fun x y p q => Llega n x y p q (h-k)) := by
  unfold En
  induction k with
  | zero => simpa only [iterar,peso,Nat.sub_zero] using l
  | succ k ih =>
    have f := ih (by omega)
    rw [show h-k=h-(k+1)+1 by omega] at f
    rw [(ultimo k n).1,(ultimo k (n+1)).1,(ultimo k n).2,(ultimo k (n+1)).2]
    exact avanza f

def Pasado81 (n i : Nat) :=
  ∀ k, 21≤k → k<i → (∃ w, En n k (Sitio81 w n)) ∧ ¬En n k Marca81

def Punto81 (n i : Nat) :=
  29 ≤ i ∧ En n i Marca81 ∧ 500*iterar i n ≤ 532*n ∧ Pasado81 n i

theorem buscar81 {n h k : Nat} {w : Casilla} (hn : 500 ≤ n)
    (l : En n k (fun x y p q => Llega n x y p q h))
    (s : En n k (Sitio81 w n)) (d : 21+w.pasos ≤ k) (b : Pasado81 n k) :
    ∃ i, i ≤ k+h ∧ Punto81 n i := by
  induction h generalizing k w with
  | zero =>
    have hc := List.all_eq_true.mp cobertura81 w s.1
    simp only [admisible81,Bool.and_eq_true,decide_eq_true_eq] at hc
    have j := antes l s.2.1 hc.1.1.1.2
    omega
  | succ h ih =>
    obtain ⟨nm,e⟩ := pasoCasilla81 hn s l
    have b' : Pasado81 n (k+1) := by
      intro j hj hj'
      by_cases a : j=k
      · subst j
        exact ⟨⟨w,s⟩,nm⟩
      exact b j hj (by omega)
    have l' := avanza l
    rw [← (ultimo k n).1,← (ultimo k (n+1)).1,← (ultimo k n).2,← (ultimo k (n+1)).2] at l' e
    rcases e with ⟨m,y,t⟩|⟨v,r,t⟩
    · exact ⟨k+1,by omega,by omega,m,y,b'⟩
    · obtain ⟨i,hi,fi⟩ := ih (k:=k+1) (w:=v) l' r (by omega) b'
      exact ⟨i,by omega,fi⟩

theorem obligada {n h : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h) :
    ∃ i, i≤h ∧ Punto81 n i := by
  obtain ⟨hh,r,_⟩ := residuo hn l
  obtain ⟨w,s,hp⟩ := entrada81 r
  obtain ⟨i,b,g⟩ := buscar81 (by omega) (desplazar81 l 21 hh) s (by omega)
    (fun j a b => by omega)
  exact ⟨i,by omega,g⟩

#print axioms obligada
end Franjas.Una
