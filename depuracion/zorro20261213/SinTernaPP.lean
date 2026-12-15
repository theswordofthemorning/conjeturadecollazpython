/- Tras dos o más impares iniciales y dos pares, la terna carece
   de visita al derecho, incluso sin pedir que el visitante sea menor. -/
import TablaDosPares
namespace RamaImpar.Dos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

theorem sinDerechaPP {s g r t m j : Nat} (c : derechaPP s g r=true)
    (u : j≤peso j m+7)
    (b : 2^j*3^(12+s)≤3^(peso j m)*2^(18+s))
    (x : 4*iterar j m=3^(s+1)*(r+3^g*t)+5) : False := by
  let k := s+1+g
  let R := 3^(s+1)*r+5
  let y := (R*((3^k+1)/2)^2)%3^k
  have d : (4*y)%3^k=R%3^k ∧
      seco (k+8) y k 7 (3^(12+s)) (2^(18+s))=true := by
    unfold derechaPP at c
    dsimp only at c
    rw [Bool.and_eq_true,beq_iff_eq] at c
    exact c
  have f : 4*iterar j m=R+3^k*t := by
    unfold R k
    rw [x,Nat.mul_add,Nat.add_right_comm _ _ 5,Nat.pow_add 3 _ g,Nat.mul_assoc]
  have l : iterar j m%3^k=y%3^k := by
    apply cancelaModulo (D:=0) (A:=4) ((by decide : Nat.Coprime 3 4).pow_left _)
    rw [Nat.add_zero,Nat.add_zero,f,Nat.add_mul_mod_self_left,d.1]
  have q := Nat.mod_add_div (iterar j m) (3^k)
  rw [l,show y%3^k=y by unfold y; exact Nat.mod_mod _ _] at q
  exact secoCorrecto d.2 q.symm u b

theorem crucePP {s n j m k g r t : Nat}
    (c : ramasPP s k g r=true) (l : k+g≤12)
    (u : j≤peso j m+7)
    (b : 2^j*3^(12+s)≤3^(peso j m)*2^(18+s))
    (p : 11≤peso 16 n) (f : iterar 16 n+1=2^s*(r+3^g*t))
    (x : 4*iterar j m=3^(s+1)*(r+3^g*t)+5) : False := by
  induction k generalizing g r t with
  | zero => simp [ramasPP] at c
  | succ k ih =>
    rw [ramasPP] at c
    simp only [Bool.or_eq_true,Bool.and_eq_true] at c
    rcases c with (c|c)|⟨⟨c0,c1⟩,c2⟩
    · exact sinDerechaPP c u b x
    · exact descartaOrigen p (by omega) f c
    have eq : r+3^g*t=r+t%3*3^g+3^(g+1)*(t/3) := by
      conv => lhs; rhs; rhs; rw [←Nat.mod_add_div t 3]
      rw [Nat.mul_add (3^g),←Nat.add_assoc,Nat.pow_succ,Nat.mul_assoc (3^g) 3,Nat.mul_comm _ (t%3)]
    rw [eq] at x f
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with v|v|v
    · rw [v,Nat.zero_mul,Nat.add_zero] at x f
      exact ih c0 (by omega) f x
    · rw [v,Nat.one_mul] at x f
      exact ih c1 (by omega) f x
    · rw [v] at x f
      exact ih c2 (by omega) f x

theorem excluyePP {s n j m q y : Nat} (a : 2≤s)
    (p : 11≤peso 16 n) (f : iterar 16 n+1=2^s*q)
    (x : 4*y=3^(s+1)*q+5)
    (v : Alcanza (16+s+2) (peso 16 n+s+3) y m j) : False := by
  obtain ⟨rfl,w,c⟩ := v
  have z := cabe (m:=0) (j:=j) (i:=0) (p:=peso 16 n+s+3-peso j m) (h:=16+s+2)
    (by simp [peso]) (by simpa [peso] using c)
  have u : j≤peso j m+7 := by omega
  by_cases h : 7≤s
  · apply sinDerechaPP (t:=3^(s-7)*q) largaPP u (alturaDerecha w c (by omega) (by omega))
    rw [Nat.pow_zero,Nat.one_mul,Nat.zero_add,←Nat.mul_assoc,←Nat.pow_add,
        show 7+1+(s-7)=s+1 by omega]
    exact x
  have d := List.all_eq_true.mp cortaPP (s-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel a] at d
  apply crucePP (n:=n) (t:=q) d (by decide) u (alturaDerecha w c (by omega) (by omega)) p
  · simpa using f
  · simpa using x

theorem sinTernaPP {s n q : Nat} (a : 2≤s)
    (p : 11≤peso 16 n) (f : iterar 16 n+1=2^s*q) (u : iterar (16+s) n%4=0) :
    iterar (16+s+2) n%3=2 ∧
    ¬Listo n (16+s+2) (peso (16+s+2) n+3) (3*iterar (16+s+2) n+2) := by
  have r : 2*iterar (16+s+1) n=iterar (16+s) n := by
    rw [(ultimo (16+s) n).1]
    rcases marcha (iterar (16+s) n) with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have t : 2*iterar (16+s+2) n=iterar (16+s+1) n := by
    rw [(ultimo (16+s+1) n).1]
    rcases marcha (iterar (16+s+1) n) with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have h := unos f
  rw [←Salidas.sumar] at h
  have g : 3^s*q%3=0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
    rw [Nat.pow_succ',Nat.mul_assoc]; omega
  refine ⟨by omega,?_⟩
  have w : peso (16+s+2) n=peso 16 n+s := by
    rw [(ultimo (16+s+1) n).2,(ultimo (16+s) n).2,sumaPesos 16 s,
        pesoUnos (show 2^s ∣ iterar 16 n+1 from ⟨_,f⟩)]
    omega
  rw [w]
  rintro ⟨m,j,_,_,v⟩
  exact excluyePP a p f (by rw [Nat.pow_succ',Nat.mul_assoc]; omega) v

#print axioms sinDerechaPP
#print axioms crucePP
#print axioms excluyePP
#print axioms sinTernaPP
end RamaImpar.Dos
