import CodexBCota240

/- Codex B. En el punto de aplicación de F4-257, los tres valores de
   verdad ya no cambian. El reloj j y el peso w se toman antes de la racha. -/
namespace CodexBTresPases
open Salidas Reinicios PrecioLibre UnSigno CodexBPrimera CodexBCorteImpar
set_option exponentiation.threshold 4096

theorem siguen {z k a : Nat} (r : z%3=2) (h : z+1=2^k*a) :
    iterar k (izquierda z)=izquierda (iterar k z) ∧
    iterar k (derecha z)=derecha (iterar k z) := by
  induction k generalizing z a with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    have g : z%2=1 := by omega
    obtain ⟨l,d,_,_,c⟩:=desde_dos z r
    have q : T z+1=2^k*(3*a) := by
      rw [Nat.mul_left_comm]
      unfold T
      split <;> omega
    simp only [iterar,l,d]
    exact ih (by omega) q

def fijos (j w u x z q k : Nat) :=
  (pase (j+q+k) (w+q+k) u x (iterar k z) ↔ pase (j+q) (w+q) u x z) ∧
  (pase (j+q+k) (w+q+k-1) u x (izquierda (iterar k z)) ↔
    pase (j+q) (w+q-1) u x (izquierda z)) ∧
  (pase (j+q+k) (w+q+k+1) u x (derecha (iterar k z)) ↔
    pase (j+q) (w+q+1) u x (derecha z))

theorem tres {n j w u x z k t : Nat} (g : frontera (n+1) 153) (hu : u≤16)
    (o : (j=389 ∧ 246≤w) ∨ (j=390 ∧ 247≤w)) (a : z+1=3^(n+1)*(2^k*t)) :
    fijos j w u x z (n+1) k := by
  rw [Nat.pow_succ',Nat.mul_assoc] at a
  have r : z%3=2 := by omega
  obtain ⟨e,f⟩:=siguen (k:=k) (a:=3*(3^n*t)) r (by rw [a];ac_rfl)
  have l : izquierda z+1=3^n*(2^k*t) := by unfold izquierda;omega
  have d : derecha z+1=3^n*(2^k*(9*t)) := by
    unfold derecha
    rw [show 3^n*(2^k*(9*t))=9*(3^n*(2^k*t)) by ac_rfl]
    omega
  have m : z+1=3^n*(2^k*(3*t)) := by rw [a];ac_rfl
  have h (v : Nat) (b : w-1≤v) := FinDeRacha.niveles (j:=j) (v:=v) (by omega)
  have b:=conserva (x:=x) g hu (h w (by omega)).1 (h w (by omega)).2 m
  have i:=conserva (x:=x) g hu (h (w-1) (by omega)).1 (h (w-1) (by omega)).2 l
  have s:=conserva (x:=x) g hu (h (w+1) (by omega)).1 (h (w+1) (by omega)).2 d
  rw [e,show w-1+(n+1)+k=w+(n+1)+k-1 by omega,show w-1+(n+1)=w+(n+1)-1 by omega] at i
  rw [f,show w+1+(n+1)+k=w+(n+1)+k+1 by omega,show w+1+(n+1)=w+(n+1)+1 by omega] at s
  exact ⟨b,i,s⟩

theorem tres240 {j w u x z k t : Nat} (hu : u≤16)
    (o : (j=389 ∧ 246≤w) ∨ (j=390 ∧ 247≤w)) (a : z+1=3^240*(2^k*t)) :
    fijos j w u x z 240 k :=
  tres CodexBCota240.primera240 hu o a

theorem tres219 {j w u x z k t : Nat} (c : parcial 219 153 85904192) (hu : u≤16)
    (o : (j=389 ∧ 246≤w) ∨ (j=390 ∧ 247≤w)) (a : z+1=3^219*(2^k*t)) :
    fijos j w u x z 219 k :=
  tres (primera219 c) hu o a

#print axioms siguen
#print axioms tres
#print axioms tres240
#print axioms tres219
end CodexBTresPases
