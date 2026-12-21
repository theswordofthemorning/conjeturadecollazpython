import RelojDoble
import Mathlib.Tactic.Ring

/- Codex B. El visitante que cambia de ciclo y la fecha tres.
   La nota n-f1db7bbcd6 de svenullrich señala el cambio de −17 a −5.
   Al añadir el caso impar se necesitan las dos fases 5 y 7.
   Para las dos fechas anteriores no se acota el reloj del visitante. -/
namespace CodexBSalto17
open Salidas UnSigno RelojDoble

theorem multiplo {x z : Nat} (p : z%3=0) (a : x≤z) : ¬visita x z := by
  rintro ⟨y,_,hy,d,e⟩
  induction d generalizing z with
  | zero => rw [iterar] at e; omega
  | succ d ih =>
    rw [sumar] at e
    change T (iterar d y)=z at e
    have h : iterar d y=2*z := by unfold T at e; split at e <;> omega
    apply ih (z:=2*z) (by omega) (by omega) h

theorem dos {x z : Nat} (u : z%9=1) (p : z%4=0) (h : 4*x≤z) :
    visita x (iterar 2 z) ↔ visita x z := by
  have t : T z = z/2 := by simp only [T];split <;> omega
  change visita x (T (T z)) ↔ visita x z
  rw [par (z:=T z) (by omega) (by omega) (by omega)]
  constructor
  · rintro ⟨y,a,b,d,e⟩
    cases d with
    | zero => rw [iterar] at e;omega
    | succ d =>
      rw [sumar] at e
      change T (iterar d y)=T z at e
      rw [t] at e
      unfold T at e
      split at e
      · exact ⟨y,a,b,d,by omega⟩
      exact False.elim (multiplo (x:=x) (z:=iterar d y)
        (by omega) (by omega) ⟨y,a,b,d,rfl⟩)
  intro v
  exact avanza v 1

theorem tres {z w : Nat} (p : z%8=0) (e : z=3*w+4) :
    iterar 3 w=iterar 3 z := by
  have m : w%8=4 := by omega
  simp only [iterar,T]
  split_ifs <;> omega

theorem vuelta7 (n q : Nat) (h : n+7 = 8*q) :
    iterar 3 n + 7 = 9*q := by
  rw [iterar, paso (12*q-10) (by omega)]
  rw [iterar, paso (6*q-5) (by omega)]
  rw [iterar, paso (9*q-7) (by omega), iterar]
  omega


theorem companero {d v : Nat} (a : 5≤d) (b : 0<v) :
    ∃ k g y, (3*d=2*k ∨ 3*d=2*k+1) ∧ (g=5 ∨ g=7) ∧
      0<y ∧ y+g=2^k*v ∧ iterar k y+7=3^d*v := by
  obtain ⟨j,hj⟩ : ∃ j, d=2*j ∨ d=2*j+1:=⟨d/2,by omega⟩
  have t : 2≤j := by omega
  have m : 64≤8^j*v := by
    exact le_trans (Nat.pow_le_pow_right (n:=8) (by decide) t)
      (Nat.le_mul_of_pos_right _ b)
  rcases hj with rfl|rfl
  · let y := 8^j*v-7
    have hy : y+7=8^j*v := by unfold y;omega
    refine ⟨3*j,7,y,Or.inl (by omega), Or.inr rfl,by omega,?_,?_⟩
    · rw [Nat.pow_mul]; exact hy
    rw [Nat.pow_mul]
    exact repetir vuelta7 j y v hy
  · let y := 8^j*(2*v)-5
    have e : 8^j*(2*v)=2*(8^j*v) := by ac_rfl
    have hy : y+5=8^j*(2*v) := by unfold y;omega
    refine ⟨3*j+1,5,y,Or.inr (by omega),Or.inl rfl,by omega,?_,?_⟩
    · rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_assoc];exact hy
    have hy':=repetir vuelta5 j y (2*v) hy
    rw [Nat.mul_left_comm] at hy'
    rw [sumar,Nat.pow_succ',Nat.pow_mul, Nat.mul_assoc]
    change T (iterar (3*j) y)+7=3*(9^j*v)
    unfold T
    split <;> omega

theorem alto {r : Nat} (a : 22≤r) : 4*2048^r≤2187^r := by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le a
  rw [Nat.pow_add,Nat.pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

theorem exacta {r x v : Nat} (a : 22≤r) (e : x+17=2^(11*r)*v)
    (p : iterar (11*r) x%8=0) :
    visita x (iterar (11*r+3) x) ∧
    (visita x (iterar (11*r+2) x) ↔ visita x (iterar (11*r) x)) := by
  have b : 0<v := by by_contra! h;rw [show v=0 by omega,Nat.mul_zero] at e;omega
  have en : x+17=2048^r*v := by rw [Nat.pow_mul] at e;exact e
  have z:=repetir vuelta17 r x v en
  have m:=Nat.mul_le_mul_right v (alto a)
  rw [Nat.mul_assoc] at m
  have h : iterar (11*r) x+17=3^(7*r)*v := by rw [Nat.pow_mul];exact z
  have l : iterar (11*r) x%9=1 := by
    rw [show 7*r=2+(7*r-2) by omega,Nat.pow_add,Nat.mul_assoc] at h
    change iterar (11*r) x+17=9*(3^(7*r-2)*v) at h
    omega
  rw [sumar (11*r) 3 x, sumar (11*r) 2 x]
  refine ⟨?_,dos (x:=x) l (by omega) (by omega)⟩
  obtain ⟨k,g,y,eq,hg,yp,hy,c⟩:=companero (d:=7*r-1) (by omega) b
  have lt : k+1≤11*r := by omega
  have gv : 16≤2^k*v := Nat.le_trans
    (Nat.pow_le_pow_right (n:=2) (by decide) (show 4≤k by omega))
    (Nat.le_mul_of_pos_right _ b)
  have pk:=Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0<2) lt)
  rw [Nat.pow_succ',Nat.mul_assoc] at pk
  have bf : y<x := by omega
  have w : iterar (11*r) x=3*iterar k y+4 := by
    rw [show 7*r=7*r-1+1 by omega,Nat.pow_succ',Nat.mul_assoc] at h
    omega
  exact ⟨y,yp,bf,k+3,by rw [sumar];exact tres p w⟩

#print axioms multiplo
#print axioms dos
#print axioms tres
#print axioms vuelta7
#print axioms companero
#print axioms alto
#print axioms exacta
end CodexBSalto17
