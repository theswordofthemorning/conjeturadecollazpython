import CodexBCaja
import Mathlib.Data.Nat.ModEq

/- Codex B · El visitante alcanza x en 3K pasos. Primero recorre K impares
   y a continuación K bloques de la forma impar, par. -/
namespace CodexBVisitante
open Salidas CodexBVisita CodexBFila
variable {x K u s a b : ℕ}

theorem pareja (K u : ℕ) : iterar (2*K) (1+4^K*u)=1+3^K*u := by
  induction K generalizing u with
  | zero => simp [iterar]
  | succ K ih =>
    have f : iterar 2 (1+4^(K+1)*u)=1+4^K*(3*u) := by
      change T (T _) = _
      rw [pow_succ']
      have e : 4*4^K*u=4*(4^K*u) := by ring
      rw [e,show 4^K*(3*u)=3*(4^K*u) by ring]
      unfold T
      split_ifs <;> omega
    rw [Nat.mul_succ,add_comm (2*K) 2,sumar,f,ih,pow_succ,mul_assoc]

theorem menor (k : 0<K) (h : 0<u) (t : 3^K ∣ 2+4^K*u) :
    ∃ y, 0<y ∧ y<1+3^K*u ∧ iterar (3*K) y=1+3^K*u := by
  obtain ⟨v,e⟩ := t
  have q : 0<v := by
    by_contra! r
    rw [show v=0 by omega,mul_zero] at e
    omega
  have p := Nat.lt_pow_self (n:=K) (a:=2) (by decide)
  have r := Nat.le_mul_of_pos_right (2^K) q
  let y := 2^K*v-1
  have f : y+1=2^K*v := by unfold y;omega
  have l : y<1+3^K*u := by
    have w : 2^K*(2+4^K*u) < 3^K*(2+3^K*u) := by
      have i := Nat.pow_lt_pow_left (show 2<3 by decide) (show K≠0 by omega)
      have j : 2^K * 4^K < 3^K*3^K := by
        rw [←mul_pow,←mul_pow]
        exact Nat.pow_lt_pow_left (by decide) (by omega)
      linarith only [i,Nat.mul_lt_mul_of_pos_right j h]
    rw [e,mul_left_comm,←f] at w
    have := Nat.lt_of_mul_lt_mul_left w
    omega
  have j := ImparesSocio.racha f
  rw [←e] at j
  have s : iterar K y=1+4^K*u := by omega
  exact ⟨y,by omega,l,by rw [show 3*K=K+2*K by omega,sumar,s,pareja]⟩

theorem solucion (h : a.Coprime b) (p : 2≤b) : ∃ u, b ∣ 2+a*u := by
  obtain ⟨z,w,g⟩ := Nat.chineseRemainder h 0 (b-2)
  obtain ⟨v,l⟩ := Nat.modEq_zero_iff_dvd.mp w
  rw [l] at g
  have r := g.add_left 2
  rw [show 2+(b-2)=b by omega] at r
  exact ⟨v,(r.dvd_iff (dvd_refl b)).mpr (dvd_refl b)⟩

theorem ambas (s K : ℕ) (a : 0<s) (b : 0<K) :
    ∃ u, 0<u ∧ ∀ j, let r := u+2^s*3^K*j
                    2^s ∣ 2+3^K*r ∧ 3^K ∣ 2+4^K*r := by
  have v : 2≤2^s := by have := Nat.lt_pow_self (n:=s) (a:=2) (by decide);omega
  have z : 2≤3^K := by have := Nat.lt_pow_self (n:=K) (a:=3) (by decide);omega
  obtain ⟨p,t⟩ := solucion (Nat.Coprime.pow K s (by decide : Nat.Coprime 3 2)) v
  obtain ⟨q,r⟩ := solucion (Nat.Coprime.pow K K (by decide : Nat.Coprime 4 3)) z
  obtain ⟨m,e,f⟩ := Nat.chineseRemainder (Nat.Coprime.pow s K (by decide : Nat.Coprime 2 3)) p q
  have l := ((e.mul_left (3^K)).add_left 2).dvd_iff (dvd_refl (2^s))
  have w := ((f.mul_left (4^K)).add_left 2).dvd_iff (dvd_refl (3^K))
  refine ⟨m+2^s*3^K,by positivity,?_⟩
  intro j
  dsimp only
  constructor
  · rw [show 2+3^K*(m+2^s*3^K+2^s*3^K*j)=
        2+3^K*m+2^s*(3^K*3^K*(j+1)) by ring]
    exact Nat.dvd_add (l.mpr t) (Nat.dvd_mul_right _ _)
  · rw [show 2+4^K*(m+2^s*3^K+2^s*3^K*j)=
        2+4^K*m+3^K*(4^K*2^s*(j+1)) by ring]
    exact Nat.dvd_add (w.mpr r) (Nat.dvd_mul_right _ _)

theorem progresion (s K : ℕ) (a : 0<s) (b : 0<K) :
    ∃ A, 1<A ∧ ∀ j, let y := A+2^s*3^(2*K)*j
                    (2^s ∣ y+1) ∧ (3^K ∣ y-1) ∧
                    ∃ z, 0<z ∧ z<y ∧ iterar (3*K) z=y := by
  obtain ⟨u,v,p⟩ := ambas s K a b
  refine ⟨1+3^K*u,Nat.lt_add_of_pos_right (by positivity),?_⟩
  intro j
  dsimp only
  let w := u+2^s*3^K*j
  have q : 1+3^K*u+2^s*3^(2*K)*j=1+3^K*w := by unfold w;rw [two_mul,pow_add];ring
  rw [q]
  have t := p j
  change (2^s ∣ 2+3^K*w) ∧ (3^K ∣ 2+4^K*w) at t
  refine ⟨by rw [show 1+3^K*w+1=2+3^K*w by omega];exact t.1,?_,menor b (by unfold w;omega) t.2⟩
  exact ⟨w,by omega⟩

end CodexBVisitante

#print axioms CodexBVisitante.pareja
#print axioms CodexBVisitante.menor
#print axioms CodexBVisitante.progresion
