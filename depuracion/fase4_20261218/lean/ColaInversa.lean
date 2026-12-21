import IntervaloVisita

/- Cubrir por listas de clases ternarias los sitios cuya inversión
   alcanza la ganancia P/Q antes de un plazo cualquiera. -/
namespace ColaInversa
open Salidas Reinicios

def alcanza (n P Q z : Nat) :=
  ∃ d≤n, ∃ y, iterar d y=z ∧ P*2^d≤Q*3^peso d y

def coste : Nat → Nat → Nat → Nat
  | 0,P,Q => if P≤Q then 1 else 0
  | n+1,P,Q => if P≤Q then 3^(n+1) else 3*coste n (2*P) Q + coste n (2*P) (3*Q)

theorem cuadrado (n P Q : Nat) : P^2*coste n P Q ≤ 3^n*Q^2 := by
  induction n generalizing P Q with
  | zero =>
    rw [coste]
    split
    next h =>
      rw [Nat.mul_one,Nat.pow_zero,Nat.one_mul]
      exact Nat.pow_le_pow_left h _
    next => simp
  | succ n ih =>
    rw [coste]
    split
    next h =>
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    next =>
      have a:=ih (2*P) Q
      have b:=ih (2*P) (3*Q)
      rw [Nat.mul_pow,Nat.mul_assoc] at a
      rw [Nat.mul_pow,Nat.mul_assoc,Nat.mul_pow,Nat.mul_left_comm (3^n)] at b
      rw [Nat.mul_add,Nat.mul_left_comm (P^2) 3,@Nat.pow_succ' 3 n,Nat.mul_assoc 3 (3^n)]
      omega

theorem separar {n P Q z : Nat} (r : Q<P) (a : alcanza (n+1) P Q z) :
    alcanza n (2*P) Q (2*z) ∨
    (z%3=2 ∧ alcanza n (2*P) (3*Q) ((2*z-1)/3)) := by
  obtain ⟨d,h,y,e,b⟩:=a
  cases d with
  | zero =>
    have :=Nat.not_le_of_lt r
    simp [peso] at b; omega
  | succ d =>
    rw [sumar] at e
    change T (iterar d y)=z at e
    rw [IntervaloVisita.suma,Nat.pow_succ 2 d,Nat.mul_comm (2^d),
      ←Nat.mul_assoc,Nat.mul_comm P] at b
    simp only [peso,Nat.add_zero] at b
    rcases Nat.mod_two_eq_zero_or_one (iterar d y) with g|g
    · rw [g,Nat.add_zero] at b
      exact Or.inl ⟨d,by omega,y,by unfold T at e; split at e <;> omega,b⟩
    have t : 3*iterar d y+1=2*z := by unfold T at e; split at e <;> omega
    rw [g,@Nat.pow_succ' 3 (peso d y),Nat.mul_left_comm Q 3,←Nat.mul_assoc] at b
    exact Or.inr ⟨by omega,d,by omega,y,by omega,b⟩

theorem doble {a : Nat} (h : a%3≠0) : (2*a)%3≠0 := by omega

theorem residuo (a b : Nat) (h : b%3≠0) :
    ∃ r<3, ∀ t, (a+b*t)%3=2 → t%3=r := by
  have q : ∀ s t : Nat, s<3 → t<3 → (a%3+b%3*s)%3=2 →
      (a%3+b%3*t)%3=2 → s=t := by
    intro s t f g
    rcases (by omega : b%3=1 ∨ b%3=2) with e|e <;> rw [e] <;> omega
  by_cases e : ∃ t, (a+b*t)%3=2
  · obtain ⟨s,p⟩:=e
    refine ⟨s%3,by omega,?_⟩
    intro t f
    apply q _ _ (by omega) (by omega)
    · rw [Nat.add_mod,Nat.mul_mod b t,Nat.add_mod_mod] at f
      exact f
    rw [Nat.add_mod,Nat.mul_mod b s,Nat.add_mod_mod] at p
    exact p
  exact ⟨0,by decide,fun t f=>False.elim (e ⟨t,f⟩)⟩

def mover (r b : Nat) (v : List Nat) := v.map (fun s=>r+b*s)

theorem membrana {r b t s : Nat} {v : List Nat} (a : s∈v) (e : t=r+b*s) :
    t∈mover r b v := List.mem_map.mpr ⟨_,a,e.symm⟩

theorem prefijos (n P Q a b : Nat) (h : b%3≠0) :
    ∃ v : List Nat, v.length≤coste n P Q ∧
      ∀ t<3^n, alcanza n P Q (a+b*t) → t∈v := by
  induction n generalizing P Q a b with
  | zero =>
    by_cases r : P≤Q
    · exact ⟨[0],by simp [coste,r],fun t z _=>by simp; omega⟩
    refine ⟨[],by simp,?_⟩
    rintro t _ ⟨d,l,y,_,u⟩
    rw [show d=0 by omega] at u
    simp [peso] at u
    omega
  | succ n ih =>
    by_cases r : P≤Q
    · exact ⟨List.range (3^(n+1)),by simp [coste,r],
        fun _ f _=>List.mem_range.mpr f⟩
    have par : ∀ j, ∃ v : List Nat, v.length≤coste n (2*P) Q ∧
        ∀ t<3^n, alcanza n (2*P) Q (2*(a+b*(j+t))) → j+t∈v := by
      intro j
      obtain ⟨v,c,d⟩:=ih (2*P) Q (2*(a+b*j)) (2*b) (doble h)
      refine ⟨mover j 1 v,by simpa [mover] using c,?_⟩
      intro t l g
      rw [Nat.mul_add b,←Nat.add_assoc a,Nat.mul_add 2,←Nat.mul_assoc 2 b] at g
      exact membrana (d t l g) (by omega)
    obtain ⟨u,p0,q0⟩:=par 0
    obtain ⟨v,p1,q1⟩:=par (3^n)
    obtain ⟨w,p2,q2⟩:=par (2*3^n)
    obtain ⟨k,hk,g⟩:=residuo a b h
    obtain ⟨e,pe,qe⟩:=ih (2*P) (3*Q) ((2*(a+b*k)-1)/3) (2*b) (doble h)
    refine ⟨u++v++w++mover k 3 e,?_,?_⟩
    · simp only [List.length_append,mover,List.length_map,coste,ite_eq_right r]
      omega
    intro t ht e0
    rw [@Nat.pow_succ' 3 n] at ht
    simp only [List.mem_append]
    rcases separar (by omega : Q<P) e0 with c|⟨z,c⟩
    · left
      by_cases a0 : t<3^n
      · left; left
        simpa using q0 t a0 (by simpa using c)
      by_cases a1 : t<2*3^n
      · left;right
        have b1 : 3^n+(t-3^n)=t := by omega
        have f:=q1 (t-3^n) (by omega) (by rwa [b1])
        rwa [b1] at f
      right
      have b2 : 2*3^n+(t-2*3^n)=t := by omega
      have f:=q2 (t-2*3^n) (by omega) (by rwa [b2])
      rwa [b2] at f
    right
    have m : t=k+3*(t/3) := by have :=g t z; omega
    have u0 : a+b*t=(a+b*k)+3*(b*(t/3)) := by
      rw [Nat.add_assoc,←Nat.mul_left_comm b 3,←Nat.mul_add,←m]
    have d0 : (2*(a+b*t)-1)/3=(2*(a+b*k)-1)/3+2*b*(t/3) := by
      rw [Nat.mul_assoc 2 b]
      rw [u0] at z ⊢
      omega
    rw [d0] at c
    exact membrana (qe (t/3) (by omega) c) m

theorem uniforme {n P Q a b : Nat} (h : b%3≠0) (w : List Nat) (no : w.Nodup)
    (p : ∀ t∈w, t<3^n ∧ alcanza n P Q (a+b*t)) :
    P^2*w.length≤3^n*Q^2 := by
  obtain ⟨v,e,g⟩:=prefijos n P Q a b h
  have d:=FranjaPalabras.inyectar w v id no
    (fun t l=>g t (p t l).1 (p t l).2) (fun _ _ _ _ f=>f)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans d e)) (cuadrado _ _ _)

theorem condicionada {n P Q a b : Nat} (h : b%3≠0) (w : List Nat) (no : w.Nodup)
    (p : ∀ t∈w, t<3^n ∧ alcanza n P Q (a+3*b*t)) :
    P^2*w.length≤3^n*(3*Q^2) := by
  obtain ⟨v,e,g⟩:=prefijos (n+1) P Q a b h
  have d : w.length≤v.length := by
    refine FranjaPalabras.inyectar w v (fun t=>3*t) no ?_ ?_
    · intro t ht
      obtain ⟨t0,j,k,y,q,u⟩:=p t ht
      apply g
      · rw [@Nat.pow_succ' 3 n]; omega
      rw [Nat.mul_left_comm b 3,←Nat.mul_assoc 3 b]
      exact ⟨j,by omega,y,q,u⟩
    intro i _ j _ t
    omega
  rw [Nat.mul_left_comm (3^n),←Nat.mul_assoc,←@Nat.pow_succ' 3 n]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans d e)) (cuadrado _ _ _)

#print axioms cuadrado
#print axioms prefijos
#print axioms uniforme
#print axioms condicionada
end ColaInversa
