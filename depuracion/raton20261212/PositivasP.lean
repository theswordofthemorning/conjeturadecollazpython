/- Los testigos positivos exigen relojes independientes, aun dentro de P. -/
import VecindadMersenne
import VerticeMersenne
namespace PositivasP
open Salidas Copa TresUnos PruebaM SieteRelojes

def maximo : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => max x (maximo n (T x))

theorem acotar {i n : Nat} (x : Nat) (hi : i≤n) : iterar i x≤maximo n x := by
  induction n generalizing i x with
  | zero =>
    rw [show i=0 by omega]
    exact Nat.le_refl _
  | succ n ih =>
    rw [maximo]
    cases i with
    | zero => exact Nat.le_max_left _ _
    | succ i => exact Nat.le_trans (ih (T x) (by omega : i≤n)) (Nat.le_max_right _ _)

theorem limite {x n M : Nat} (he : iterar n x=1 ∨ iterar n x=2)
    (hc : maximo n x<M) (hm : 2<M) (i : Nat) : iterar i x<M := by
  by_cases hh : i≤n
  · exact Nat.lt_of_le_of_lt (acotar x hh) hc
  rw [show i=n+(i-n) by omega,sumar]
  rcases he with h|h
  · rw [h,(uno _).1]
    omega
  rw [h,show 2=T 1 by decide,←abrir,(uno _).1]
  omega

def Testigo (x n M : Nat) :=
  (iterar n x=2 ∧ maximo n x<M) ∧
  ∀ k : Fin 7, iterar n (destino x (k.val+1))=1 ∧ maximo n (destino x (k.val+1))<M

instance (x n M : Nat) : Decidable (Testigo x n M) := by unfold Testigo; infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem pequeno : Testigo 2828 148 (2^34) := by decide +kernel
theorem doce : Testigo (Y 12) 872 (2^120) := by decide +kernel

theorem datos {x n M d : Nat} (ht : Testigo x n M) (hd : 1≤d) (hu : d≤7) :
    iterar n (destino x d)=1 ∧ maximo n (destino x d)<M := by
  have hh := ht.2 ⟨d-1,by omega⟩
  simp only [Nat.sub_add_cancel hd] at hh
  exact hh

theorem opuestas {x n M d : Nat} (ht : Testigo x n M) (hd : 1≤d) (hu : d≤7) :
    Junta x (destino x d) ∧ ∀ i, iterar i x ≠ iterar i (destino x d) := by
  have hh := (datos ht hd hu).1
  refine ⟨⟨n+1,n,?_⟩,fun i he => DesfaseTrece.separados hh ht.1.1 i he.symm⟩
  rw [sumar,hh,ht.1.1]
  decide

#print axioms pequeno
#print axioms doce
#print axioms opuestas

theorem escalar {a b t s p u v : Nat} (ha : a<t) (hb : b<t)
    (he : a+2^u*3^s*t=b+2^v*3^p*t) : a=b ∧ u=v := by
  have hc := congrArg (· % t) he
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at hc
  rw [hc] at he
  exact ⟨hc,(Fuego.exponentes (Nat.eq_of_mul_eq_mul_right (by omega : 0<t)
    (Nat.add_left_cancel he))).1⟩

theorem sombra {i h : Nat} (hi : i≤h) (x t s : Nat) :
    iterar i (x+2^h*(3^s*t))=iterar i x+2^(h-i)*3^(peso i x+s)*t := by
  have hp : 2^h=2^i*2^(h-i) := by rw [←Nat.pow_add,Nat.add_sub_of_le hi]
  rw [hp,Nat.mul_assoc,trasladar,Nat.mul_left_comm (3^_) (2^(h-i)),
    ←Nat.mul_assoc (3^_),←Nat.pow_add,←Nat.mul_assoc]

theorem vecinos {x n M d t h i j : Nat} (ht : Testigo x n M) (hm : 2<M)
    (hl : M≤t) (hd : 1≤d) (hu : d≤7) (hi : i≤h) (hj : j≤h) :
    iterar i (x+2^h*t) ≠ iterar j (destino (x+2^h*t) d) := by
  intro he
  obtain ⟨ha,hb⟩ := datos ht hd hu
  have h1 := Nat.lt_of_lt_of_le (limite (Or.inr ht.1.1) ht.1.2 hm i) hl
  have h2 := Nat.lt_of_lt_of_le (limite (Or.inl ha) hb hm j) hl
  have hf := sombra hi x t 0
  rw [Nat.pow_zero,Nat.one_mul] at hf
  rw [hf,Dirigir.desplazar,Nat.mul_left_comm (9^d) (2^h),
    show 9^d=3^(2*d) by rw [Nat.pow_mul],sombra hj] at he
  obtain ⟨hg,hh⟩ := escalar h1 h2 he
  rw [show j=i by omega] at hg
  exact (opuestas ht hd hu).2 i hg

theorem entorno_p {h d t i j : Nat} (ht : 0<t)
    (hd : 1≤d) (hu : d≤7) (hi : i+30≤h) (hj : j+30≤h) :
    let x := 2828+2^h*(27*t)
    iterar i x ≠ iterar j (destino x d) := by
  intro x
  have hx : x=2828+2^(h-30)*(2^30*(27*t)) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel (by omega)]
  rw [hx]
  exact vecinos pequeno (by decide) (by omega) hd hu (by omega) (by omega)

#print axioms vecinos
#print axioms entorno_p

theorem entorno_y {m d t i j : Nat} (hm : 6≤m) (ht : 0<t)
    (hd : 1≤d) (hu : d≤7) (hi : i≤m+57) (hj : j≤m+57) :
    iterar i (Y (12+2^m*t)) ≠ iterar j (destino (Y (12+2^m*t)) d) := by
  obtain ⟨q,hq⟩ := factor m t
  have hl : 76+2*(m+3)+1≤2*2^m := by
    clear hi hj hq
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hh : m=5
      · subst m; decide
      have := ih (by omega)
      rw [Nat.pow_succ]
      omega
  have hn := Nat.le_trans hl (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ ht))
  have hp : 2^120≤q := Nat.le_trans (by decide : 2^120≤3^76)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 76≤76+(m+3))) (grande hn hq))
  rw [traslado_y hq]
  exact vecinos doce (by decide) (Nat.le_trans hp (Nat.le_mul_of_pos_left _ (by decide)))
    hd hu hi hj

theorem superior (m : Nat) :
    ∃ t L, 0<t ∧ L≤Dirigir.cota 7 (m+57) ∧
      ∀ d, d≤7 → iterar L (Y (12+2^m*t))=iterar L (destino (Y (12+2^m*t)) d) := by
  obtain ⟨l,v,hl,hv,h⟩ := saltos_y 12 m 7
  exact ⟨v+2^l*1,m+57+l,by have := Nat.two_pow_pos l; omega,hl,h 1⟩

#print axioms entorno_y
#print axioms superior
end PositivasP
