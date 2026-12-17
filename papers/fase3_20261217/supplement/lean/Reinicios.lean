/- Dos clases completas de pares consecutivos. El control de plazos
   inferiores se hace por separado con la cadena de Leonas. -/
import Salidas
namespace Reinicios
open Salidas

def peso : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => x%2 + peso k (T x)

def libre : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,x,y => (x%2 + y%2 != 0) && (k != 0 || x%2 != y%2) && libre k (T x) (T y)

theorem sigue {k x y : Nat} (h : libre k x y=true) :
    ∀ i<k, iterar i x ≠ iterar i y ∧ 0 < iterar i x%2 + iterar i y%2 := by
  induction k generalizing x y with
  | zero => omega
  | succ k ih =>
    simp only [libre, Bool.and_eq_true, Bool.or_eq_true,bne_iff_ne] at h
    intro i hi
    cases i with
    | zero =>
      rw [iterar,iterar]
      refine ⟨?_,by omega⟩
      intro e
      subst y
      have hk : 0<k := by omega
      exact (ih h.2 0 hk).1 rfl
    | succ i => exact ih h.2 i (by omega)

theorem bit (x k b : Nat) :
    (x+2^(k+1)*b)%2=x%2 ∧
    T (x+2^(k+1)*b) = T x + 2^k*(3^(x%2)*b) := by
  rw [Nat.pow_succ',Nat.mul_assoc]
  have e : (x+2*(2^k*b))%2=x%2 := by omega
  refine ⟨e,?_⟩
  unfold T
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [h,Nat.pow_zero,Nat.one_mul]
    simp only [if_true]
    omega
  · rw [h,Nat.pow_one,←Nat.mul_assoc (2^k), Nat.mul_comm (2^k) 3, Nat.mul_assoc 3]
    simp only [Nat.one_ne_zero, if_false]
    omega

theorem alzar (k x b : Nat) :
    iterar k (x+2^k*b)=iterar k x+3^peso k x*b ∧
    peso k (x+2^k*b)=peso k x := by
  induction k generalizing x b with
  | zero => simp [iterar,peso]
  | succ k ih =>
    obtain ⟨hi, hp⟩ := ih (T x) (3^(x%2)*b)
    rw [iterar, iterar, peso, peso, (bit x k b).1, (bit x k b).2,hi,hp,
        Nat.pow_add,Nat.mul_comm (3^(x%2)) (3^peso k (T x)),Nat.mul_assoc]
    exact ⟨rfl,rfl⟩

theorem alzar_libre (k x y b c : Nat) :
    libre k (x+2^k*b) (y+2^k*c)=libre k x y := by
  induction k generalizing x y b c with
  | zero => rfl
  | succ k ih =>
    rw [libre,libre,(bit x k b).1,(bit y k c).1,(bit x k b).2,(bit y k c).2,ih]

def Control (k r s a b : Nat) : Prop :=
    libre k r (r+1) = true ∧ peso k r=s ∧ peso k (r+1)=s ∧
    iterar k r=a ∧ iterar k (r+1)=b

theorem clase {k r s a b : Nat} (h : Control k r s a b) (u : Nat) :
    Control k (r+2^k*u) s (a+3^s*u) (b+3^s*u) := by
  obtain ⟨hl,hx,hy,ha,hb⟩ := h
  unfold Control
  rw [show r+2^k*u+1=r+1+2^k*u by omega,alzar_libre,hl,
    (alzar k r u).1,(alzar k (r+1) u).1,(alzar k r u).2,(alzar k (r+1) u).2,hx,hy,ha,hb]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem retorno (u : Nat) :
    Control 51 (1513982993104891+2^51*u) 35
      (33638384699339849+3^35*u) (33638384699339848+3^35*u) := by
  apply clase
  unfold Control
  decide +kernel

theorem fusion (u : Nat) :
    Control 58 (264810192172307783+2^58*u) 39
      (3723264435858656327+3^39*u) (3723264435858656327+3^39*u) := by
  apply clase
  unfold Control
  decide +kernel

#print axioms sigue
#print axioms alzar
#print axioms clase
#print axioms retorno
#print axioms fusion
end Reinicios
