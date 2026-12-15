/- El valor de un encuentro en los niveles de la salida ya fuerza el
   peso correcto. Se puede observar únicamente el sitio de reunión. -/
import CriterioVecinos
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

theorem separados {a b h q : Nat} (h1 : h<a) (h2 : b<a) (hq : 0<q) :
    3^b*q+3^h<3^a*q := by
  cases a with
  | zero => omega
  | succ a =>
    have u := Nat.mul_le_mul_right q (Nat.pow_le_pow_right (n:=3) (by decide) (show b≤a by omega))
    have v := Nat.mul_le_mul_right q (Nat.pow_le_pow_right (n:=3) (by decide) (show h≤a by omega))
    have g := Nat.mul_le_mul_left (3^h) (show 1≤q from hq)
    have p := Nat.pow_pos (n:=h) (by decide : 0<3)
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega

theorem mismoPeso {s x L y h q : Nat}
    (c : x+1=3^s*q) (d : y+1=3^L*q)
    (hs : h-peso h x<s) (f : iterar h y=iterar h x) :
    L+peso h y=s+peso h x := by
  have hq : 0<q := by
    cases q with
    | zero => rw [Nat.mul_zero] at c; omega
    | succ => omega
  have u := errorAumentado h x
  have v := errorAumentado h y
  rw [c,←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm (peso h x)] at u
  rw [f,d,←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm (peso h y)] at v
  rcases Nat.lt_trichotomy (L+peso h y) (s+peso h x) with a|a|a
  · have := separados (by omega : h<s+peso h x) a hq; omega
  · exact a
  · have := separados (by omega : h<L+peso h y) a hq; omega

theorem ligero {n s q : Nat} (lo : peso 16 n≤10) (hs : 17≤s)
    (x : iterar 16 n+1=2^s*q) : Directa n 16 := by
  have hq : 0<q := by
    cases q with
    | zero => rw [Nat.mul_zero] at x; omega
    | succ => omega
  have g := Nat.mul_le_mul_right q (Nat.pow_le_pow_right (n:=2) (by decide) hs)
  have u := (errorAumentado 16 n).2
  have w := Nat.pow_le_pow_right (n:=3) (by decide) lo
  have v := Nat.mul_le_mul_right (n+1) w
  apply daDirecta
  refine ⟨iterar 16 n,0,by omega,by omega,?_⟩
  unfold Alcanza
  rw [iterar,peso,Nat.sub_zero,Nat.pow_zero,Nat.one_mul,Nat.pow_add 3]
  exact ⟨rfl,by omega,by omega⟩

def Encuentro (n s q x h L : Nat) : Prop :=
  L≤s+6 ∧ s≤L+(h-peso h x) ∧
  admite28 n (L-(s-12)) ∧ iterar h (3^L*q-1)=iterar h x

theorem porEncuentros {n s q x h : Nat}
    (r : iterar 16 n+1=2^s*q) (c : x+1=3^s*q)
    (hs : 4*(h-peso h x)+17≤s) :
    Directa n (16+s+h) ↔ peso 16 n≤10 ∨ ∃ L, Encuentro n s q x h L := by
  by_cases b : peso 16 n≤10
  · have d := avanza (ligero b (by omega) r) (s+h)
    rw [←Nat.add_assoc] at d
    exact ⟨fun _ => Or.inl b,fun _ => d⟩
  rw [criterio (by omega : 11≤peso 16 n) r c hs]
  constructor
  · rintro ⟨L,a,j,i,v,_⟩
    exact Or.inr ⟨L,a,j,i,v⟩
  · rintro (e|⟨L,a,j,i,v⟩)
    · omega
    have hq : 0<q := by
      cases q with
      | zero => rw [Nat.mul_zero] at c; omega
      | succ => omega
    have d := Nat.mul_pos (Nat.pow_pos (n:=L) (by decide : 0<3)) hq
    exact ⟨L,a,j,i,v,mismoPeso c (by omega : 3^L*q-1+1=3^L*q) (by omega) v⟩

#print axioms mismoPeso
#print axioms ligero
#print axioms porEncuentros
end RamaImpar
