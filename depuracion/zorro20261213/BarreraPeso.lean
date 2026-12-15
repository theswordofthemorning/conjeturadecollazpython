/- Tritonas. Toda mejora proporcional debe salir de la región
   en que la ventaja efectiva de peso del camino a 1 es a lo sumo uno. -/
import PeriodoPotencias
namespace Tritonas.Barrera
open TresMarcas.Ultimo.Potencias Salidas Reinicios

def Dentro : Nat → Nat → Nat → Prop
  | 0,u,v => 3*v≤u+1
  | a+1,u,v => v+2^a≤3^a*(u+1)+1

theorem paso {a b u v : Nat} (p : Dentro a u v) (e : b+u%2=a+v%2) :
    Dentro b (T u) (T v) := by
  have x : 2*T u=3^(u%2)*u+u%2 := by
    unfold T
    rcases Nat.mod_two_eq_zero_or_one u with t|t <;> simp [t] <;> omega
  have y : 2*T v=3^(v%2)*v+v%2 := by
    unfold T
    rcases Nat.mod_two_eq_zero_or_one v with t|t <;> simp [t] <;> omega
  cases a with
  | zero =>
    rw [Dentro] at p
    rcases Nat.mod_two_eq_zero_or_one u with m|m <;>
      rcases Nat.mod_two_eq_zero_or_one v with n|n <;>
      rw [m] at x <;> rw [n] at y <;>
      first | omega | (rw [show b=0 by omega,Dentro]; omega) |
        (rw [show b=1 by omega,Dentro]; omega)
  | succ a =>
    rw [Dentro] at p
    have l := Nat.pow_le_pow_left (by decide : 2≤3) a
    have z := Nat.pow_pos (by decide : 0<2) (n:=a)
    rcases Nat.mod_two_eq_zero_or_one u with m|m <;>
      rcases Nat.mod_two_eq_zero_or_one v with n|n <;>
      rw [m] at x <;> rw [n] at y
    · rw [show b=a+1 by omega,Dentro]
      have := congrArg (fun t => 3^a*t) x
      grind
    · rw [show b=a+1+1 by omega,Dentro,Nat.pow_succ 2 a,Nat.pow_succ 3 a]
      have := congrArg (fun t => 3^a*t) x
      grind
    · rw [show b=a by omega]
      cases a with
      | zero => rw [Dentro]; omega
      | succ a =>
        rw [Dentro]
        rw [Nat.pow_succ 2 a,Nat.pow_succ 3 a] at p
        have := congrArg (fun t => 3^a*t) x
        grind
    rw [show b=a+1 by omega,Dentro]
    have := congrArg (fun t => 3^a*t) x
    grind

theorem recorre {a u v t : Nat} (p : Dentro a u v)
    (h : ∀ i≤t, peso i u ≤ a+peso i v) :
    Dentro (a+peso t v-peso t u) (iterar t u) (iterar t v) := by
  induction t with
  | zero => simpa [peso,iterar] using p
  | succ t ih =>
    have r := ih (fun i l => h i (by omega))
    have c := h t (by omega)
    have e := h (t+1) (by omega)
    rw [sumar,sumar]
    apply paso r
    rw [sumaPeso,sumaPeso,peso,peso,peso,peso] at e ⊢
    omega

theorem aditivo (t x : Nat) :
    3^(peso t x)*(x+1) ≤ 2^t*iterar t x+2^(peso t x) := by
  induction t generalizing x with
  | zero => simp [peso,iterar]
  | succ t ih =>
    have h := ih (T x)
    have p := Nat.pow_le_pow_left (by decide : 2≤3) (peso t (T x))
    have y : 2*T x=3^(x%2)*x+x%2 := by
      unfold T
      rcases Nat.mod_two_eq_zero_or_one x with t|t <;> simp [t] <;> omega
    rw [peso,Nat.pow_add,Nat.pow_add,Nat.pow_succ,iterar]
    rcases Nat.mod_two_eq_zero_or_one x with e|e <;> rw [e] at y ⊢ <;>
      have := congrArg (fun u => 3^(peso t (T x))*u) y <;> grind


theorem necesaria {a u v t l w k : Nat} (p : Dentro a u v)
    (e : peso (t+l) u+1=a+peso t v) (h : iterar (t+l) u=1)
    (z : iterar t v=2^l+w) (x : 0<w) (y : peso l w=k+1) (c : l≤2*k) :
    ∃ i, i<t ∧ a+peso i v<peso i u := by
  apply Classical.byContradiction
  intro falso
  rw [sumaPeso] at e
  rw [sumar] at h
  have r : ∀ i≤t, peso i u≤a+peso i v := by
    intro i l
    by_cases d : i=t
    · subst i; omega
    exact Nat.le_of_not_gt (fun b => falso ⟨i,by omega,b⟩)
  have f := recorre p r
  rw [show a+peso t v-peso t u=peso l (iterar t u)+1 by omega,Dentro,z] at f
  have m := aditivo l (iterar t u)
  rw [h,Nat.mul_one] at m
  have uno : w=1 := by omega
  rw [uno] at y
  have := unoDos l
  omega

theorem ordenDirecto {u t l w k : Nat}
    (e : peso (t+l) u=peso t (3*u+2)+1) (h : iterar (t+l) u=1)
    (z : iterar t (3*u+2)=2^l+w) (x : 0<w) (y : peso l w=k+1) (c : l≤2*k) :
    ∃ i, i<t ∧ peso i (3*u+2)+3≤peso i u := by
  obtain ⟨i,r,d⟩ := necesaria (a:=2) (by rw [Dentro]; omega) (by omega) h z x y c
  exact ⟨i,r,by omega⟩

theorem ordenCruzado {v t l w k : Nat}
    (e : peso (t+l) (3*v+2)+1=peso t v) (h : iterar (t+l) (3*v+2)=1)
    (z : iterar t v=2^l+w) (x : 0<w) (y : peso l w=k+1) (c : l≤2*k) :
    ∃ i, i<t ∧ peso i v<peso i (3*v+2) := by
  simpa only [Nat.zero_add] using necesaria (a:=0) (by rw [Dentro]; omega) (by omega) h z x y c

#print axioms paso
#print axioms aditivo
#print axioms ordenDirecto
#print axioms ordenCruzado
end Tritonas.Barrera
