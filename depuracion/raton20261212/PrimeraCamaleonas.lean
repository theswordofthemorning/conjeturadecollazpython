/- Testigos de primera bajada cerca del máximo asintótico de tramos por paso. -/
import BordeCamaleonas
namespace Camaleonas
open Salidas TresUnos

def Primera (j x : Nat) := iterar j x<x ∧ ∀ i, i<j → x≤iterar i x

theorem completa {w : Palabra} {x j : Nat} (h : Firme w)
    (hw : bits j x=w++[false]) (hx : 3^j<x) (hd : 3^peso j x < 2^j) :
    Primera j x := by
  constructor
  · apply Nat.lt_of_not_ge
    intro he
    have hp := (Dirigir.producto j x).2
    have ht := Nat.mul_le_mul_right x (show 3^peso j x+1≤2^j from hd)
    rw [Nat.add_mul,Nat.one_mul] at ht
    have := Nat.mul_le_mul_left (2^j) he
    omega
  intro i hi
  have hl := congrArg List.length hw
  rw [bits_largo,List.length_append] at hl
  have ht : i≤w.length := by rw [show [false].length=1 by rfl] at hl; omega
  have hc := contar_prefijo x i j (by omega)
  rw [hw,List.take_append_of_le_length ht] at hc
  have hu := h i ht
  rw [hc] at hu
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right x hu)
    (Dirigir.producto i x).1) (Nat.pow_pos (by decide : 0<2))

theorem levantar (w : Palabra) (A : Nat) : ∃ x, A<x ∧ x%3≠0 ∧ bits w.length x=w := by
  obtain ⟨n,hn,hu⟩ := realizar_bits w
  obtain ⟨t,ht⟩ := ajustar w.length (n+2^w.length*A)
  rw [Nat.add_assoc,←Nat.mul_add] at ht
  have := Nat.mul_le_mul_right (A+t) (show 1≤2^w.length from Nat.pow_pos (by decide))
  exact ⟨_,by omega,by omega,hu (A+t)⟩

theorem primera {a b : Nat} (ha : 0<a)
    (h₀ : 2^(10*a+2*b) ≤ 3^(9*a+b))
    (h₁ : 3^(9*a+(b+1)) < 2^(10*a+2*(b+1))) (A : Nat) :
    ∃ x, A<x ∧ x%3≠0 ∧ Primera (10*a+2*(b+1)) x ∧
      peso (10*a+2*(b+1)) x=9*a+(b+1) ∧ tramos (10*a+2*(b+1)) x=2*a+(b+1) := by
  obtain ⟨hl,hq,_,hr⟩ := medidas ha (b+1)
  obtain ⟨x,hx,ht,hw⟩ := levantar (borde a (b+1)) (A+3^(10*a+2*(b+1)))
  rw [hl] at hw
  have he : peso (10*a+2*(b+1)) x=9*a+(b+1) := by rw [←(contar _ _).1,hw,hq]
  refine ⟨x,Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hx,ht,?_,he,by rw [tramos,hw,hr]⟩
  have ho : Firme [true] := by
    intro i hi
    have : i=0 ∨ i=1 := by simp at hi; omega
    rcases this with rfl|rfl <;> decide
  rw [borde,show [true,false]=[true]++[false] by rfl,←List.append_assoc] at hw
  exact completa (unir_firmes (firmes ha b h₀) ho) hw (by omega) (by rwa [he])

theorem sencilla {j x : Nat} (h : Primera j x) : Simple j x :=
  hasta_record fun i hi => Nat.lt_of_lt_of_le h.1 (h.2 i hi)

theorem al_final {j x : Nat} (h : Primera j x) : x≤2*iterar j x := by
  cases j with
  | zero => have ht := h.1; rw [iterar] at ht; omega
  | succ j =>
    have hh := h.2 j (by omega)
    rw [sumar]
    change x≤2*T (iterar j x)
    unfold T
    split <;> omega

theorem techo_primera {j x : Nat} (hx : 2≤x) (h : Primera j x) :
    2^(6*j)*3^(8*tramos j x) ≤ 64*(1+peso j x)*3^(7*j+7) := by
  have hp := por_tramos (k:=1) (by omega : 0<x) (sencilla h) (fun i hi =>
    Nat.le_trans hx (h.2 i hi))
  have ht := Nat.mul_le_mul_left (2^j) (al_final h)
  rw [Nat.mul_left_comm] at ht
  have hc := Nat.pow_le_pow_left ht 6
  rw [Nat.mul_pow,Nat.mul_pow 2 (2^j*iterar j x)] at hc
  have hh := Nat.mul_le_mul_right (3^(8*tramos j x)) hc
  have hn := Nat.mul_le_mul_left (2^6) hp
  rw [Nat.one_mul] at hn
  rw [Nat.mul_assoc (2^6)] at hh
  have hf := Nat.le_trans hh hn
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=6) (by omega : 0<x))
  rw [show 6*j=j*6 by omega,Nat.pow_mul,show 64=2^6 by rfl]
  simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hf

#print axioms primera
#print axioms techo_primera
end Camaleonas
