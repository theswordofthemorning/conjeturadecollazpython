/- Tritonas. Separación relativa de las llegadas a 1 con menos de D
   impares. Se recorre el árbol hacia atrás con un presupuesto de q impares. -/
import Reinicios
namespace Tritonas.Margen
open Reinicios Salidas

def Lejos (M a x h : Nat) : Prop :=
  a*x+h ≤ M*h ∨ (M+1)*h ≤ a*x

def Corte (M a x h q : Nat) : Prop :=
  a*x+h ≤ M*h ∨ (M+1)*h*2^q+a*3^q ≤ a*(x+1)*2^q

def busca (M : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_ => false
  | n+1,a,x,h,q =>
    decide (a*x+h ≤ M*h ∨ (M+1)*h*2^q+a*3^q ≤ a*(x+1)*2^q) ||
    (busca M n a (2*x) (2*h) q &&
      (q == 0 || x%3 != 2 || busca M n (a*3) ((2*x-1)/3) (2*h) (q-1)))

def verifica (M G n : Nat) : Bool :=
  (List.range G).all fun i => busca M n (M*3^(i+1)) 1 1 (G-(i+1))

theorem orden (a q : Nat) : a*2^q ≤ a*3^q :=
  Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by decide) q)

theorem final {M a x h q : Nat} (c : Corte M a x h q) : Lejos M a x h := by
  rcases c with c|c
  · exact Or.inl c
  right
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0<2) (n:=q))
  have := orden a q
  grind

theorem par {M a x h q : Nat} (c : Corte M a x h q) : Corte M a (2*x) (2*h) q := by
  have := orden a q
  unfold Corte at *
  grind

theorem impar {M a x y h q : Nat} (c : Corte M a x h (q+1)) (e : 2*x=3*y+1) :
    Corte M (a*3) y (2*h) q := by
  unfold Corte at *
  rw [Nat.pow_succ,Nat.pow_succ] at c
  have ea := congrArg (fun t => a*t) e
  have eb := congrArg (fun t => a*t*2^q) e
  grind

def Seguro (M a x h q : Nat) : Prop := ∃ n, busca M n a x h q=true

theorem abre {M a x h q : Nat} (s : Seguro M a x h q) :
    Corte M a x h q ∨
    (Seguro M a (2*x) (2*h) q ∧
      (0<q → x%3=2 → Seguro M (a*3) ((2*x-1)/3) (2*h) (q-1))) := by
  obtain ⟨_|n,v⟩ := s
  · contradiction
  simp only [busca,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,bne_iff_ne] at v
  rcases v with v|⟨l,r⟩
  · exact Or.inl v
  exact Or.inr ⟨⟨n,l⟩,fun p e => ⟨n,by rcases r with (t|t)|t <;> first | omega | exact t⟩⟩

theorem seguro {M a x h q : Nat} (s : Corte M a x h q) : Seguro M a x h q :=
  ⟨1,by simp only [busca,Bool.or_eq_true,decide_eq_true_eq]; exact Or.inl s⟩

theorem separa {M a x h q : Nat} (s : Seguro M a x h q) : Lejos M a x h := by
  obtain ⟨n,v⟩ := s
  induction n generalizing x h with
  | zero => contradiction
  | succ n ih =>
    simp only [busca,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
    rcases v with v|v
    · exact final (q:=q) v
    have := ih v.1
    unfold Lejos at *
    grind

theorem anterior {M a x h q : Nat} (s : Seguro M a (T x) h q) (p : x%2 ≤ q) :
    Seguro M (a*3^(x%2)) x (2*h) (q-x%2) := by
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · have v : x=2*T x := by unfold T; rw [if_pos e]; omega
    rw [e,Nat.pow_zero,Nat.mul_one,Nat.sub_zero]
    have z : Seguro M a (2*T x) (2*h) q := by
      rcases abre s with c|c
      · exact seguro (par c)
      exact c.1
    rwa [←v] at z
  have v : 2*T x=3*x+1 := by unfold T; rw [if_neg (by omega)]; omega
  rw [e,Nat.pow_one]
  rcases abre s with c|c
  · cases q with
    | zero => omega
    | succ q => exact seguro (impar c v)
  have z := c.2 (by omega) (by omega)
  rwa [show (2*T x-1)/3=x by omega] at z

theorem recorre {M a x h q i : Nat} (s : Seguro M a (iterar i x) h q)
    (p : peso i x≤q) :
    Seguro M (a*3^(peso i x)) x (2^i*h) (q-peso i x) := by
  induction i generalizing x with
  | zero => simpa [peso,iterar] using s
  | succ i ih =>
    rw [iterar] at s
    rw [peso] at p ⊢
    have z := anterior (ih s (by omega)) (by omega)
    rwa [Nat.pow_succ',Nat.mul_assoc 2,Nat.pow_add,Nat.mul_comm (3^(x%2)),
      ←Nat.mul_assoc, Nat.add_comm (x%2),←Nat.sub_sub]

theorem margen {M G n x i D : Nat} (v : verifica M G n=true)
    (h : iterar i x=1) (p : peso i x<D) (d : D≤G) :
    Lejos M (M*3^D) x (2^i) := by
  have b := List.all_eq_true.mp v (D-peso i x-1)
    (List.mem_range.mpr (by omega))
  have e : D-peso i x-1+1=D-peso i x := by omega
  rw [e,←h] at b
  have u := recorre (i:=i) ⟨n,b⟩ (by omega)
  rw [Nat.mul_assoc M,←Nat.pow_add,show D-peso i x+peso i x=D by omega,
    h,Nat.mul_one] at u
  exact separa u

#print axioms margen
end Tritonas.Margen
