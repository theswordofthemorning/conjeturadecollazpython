/- Elección del vecino por la parte impar y el último par de la racha. -/
import InduccionTercero
namespace VecinasPrefijo
open Salidas RachaVisitante Copa

def FinImpar (a F : Nat) := ∃ r u, a+1=2^r*u ∧ u%2=1 ∧ F=3^r*u

theorem existe (a : Nat) : ∃ F, FinImpar a F ∧ F%2=1 := by
  obtain ⟨r,u,h,o⟩ := factor (a:=a+1) (by omega)
  have l : 3^r%2=1 := by rw [Nat.pow_mod]; simp
  exact ⟨3^r*u,⟨r,u,h,o,rfl⟩,by rw [Nat.mul_mod,l,o]⟩

theorem inferior {a F : Nat} (h : FinImpar a F) (p : a%2=1) (f : F%4=1) :
    Junta a (a/2) := by
  obtain ⟨r,u,b,o,rfl⟩ := h
  have y := Triangulo.racha _ _ _ b
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.pow_succ',Nat.mul_assoc] at b y f
    have v : a/2+1=2^r*u := by omega
    exact ⟨_,_,unir y (Triangulo.racha _ _ _ v) (by omega)⟩

theorem superior {a F : Nat} (h : FinImpar a F) (f : F%4=3) :
    Junta a (2*a+1) := by
  obtain ⟨r,u,b,_,rfl⟩ := h
  have v : 2*a+1+1=2^(r+1)*u := by rw [Nat.pow_succ',Nat.mul_assoc]; omega
  have x := Triangulo.racha _ _ _ v
  rw [Nat.pow_succ',Nat.mul_assoc] at x
  exact ⟨_,_,(unir x (Triangulo.racha _ _ _ b) f).symm⟩

def Baja (a b : Nat) :=
    (a%2=0 ∧ b=a/2) ∨
    (a>1 ∧ a%4=1 ∧ 4*b=3*a+1) ∨
    (a%3=2 ∧ 3*b+1=2*a) ∨
    (a>1 ∧ a%2=1 ∧ b=a/2 ∧ ∃ F, FinImpar a F ∧ F%4=1)

theorem junta {a b : Nat} (l : Baja a b) : Junta a b := by
  rcases l with ⟨e,rfl⟩|⟨_,e,f⟩|⟨e,f⟩|⟨_,e,rfl,F,h,r⟩
  · refine ⟨1,0,?_⟩
    change T a=a/2
    unfold T; split <;> omega
  · refine ⟨2,0,?_⟩
    change T (T a)=b
    unfold T; split <;> split <;> omega
  · refine ⟨0,1,?_⟩
    change a=T b
    unfold T; split <;> omega
  exact inferior h e r

theorem menor {a b : Nat} (g : 0<a) (l : Baja a b) :
    0<b ∧ b<a ∧ 4*(b-1)≤3*(a-1) := by
  unfold Baja at l
  omega

inductive Camino : Nat → Nat → Nat → Prop
  | fin (a : Nat) : Camino a 0 a
  | paso {a b n c : Nat} : Baja a b → Camino b n c → Camino a (n+1) c

theorem cota {a b n : Nat} (g : 0<a) (p : Camino a n b) :
    0<b ∧ (n=0 ∨ 3*4^n≤4*(3^n*(a-1))) ∧ 4^n*(b-1)≤3^n*(a-1) := by
  induction p with
  | fin a => simpa using g
  | @paso a b n c l _ ih =>
    obtain ⟨u,v,w⟩ := menor g l
    obtain ⟨m,r,t⟩ := ih u
    have e := Nat.mul_le_mul_left (3^n) w
    rw [Nat.mul_left_comm _ 4,Nat.mul_left_comm _ 3] at e
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    refine ⟨m,?_,by omega⟩
    rcases r with r|r
    · subst n; omega
    omega

theorem fin_comun {a b n : Nat} (p : Camino a n b) : Llega a ↔ Llega b := by
  induction p with
  | fin => rfl
  | paso h _ ih => exact (mismo_fin (junta h)).trans ih

#print axioms inferior
#print axioms superior
#print axioms junta
#print axioms menor
#print axioms cota
#print axioms fin_comun
end VecinasPrefijo
