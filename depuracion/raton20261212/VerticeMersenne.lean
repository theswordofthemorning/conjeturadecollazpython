/- Mismo vértice para el bloque de exponentes, la cola de −88 y los saltos de P. -/
import ProgresionesMersenne

namespace PruebaM
open PuentesP SieteRelojes Salidas

def Y (n : Nat) := Nucleo 16180 (9^n)

theorem en_p (n : Nat) : Y n%27=20 :=
  (inicio (b:=16180) (t:=9^n) (by decide) (Nat.pow_pos (by decide))).2.1

theorem traslado_y {m n v q : Nat} (hv : 9^(2^m*v)=1+2^(m+3)*q) :
    Y (n+2^m*v)=Y n+2^(m+57)*(27*9^n*q) := by
  have ha (i : Nat) : Y i+16180=2^54*(27*9^i) :=
    (inicio (b:=16180) (t:=9^i) (by decide) (Nat.pow_pos (by decide))).1
  have hh := ha (n+2^m*v)
  rw [Nat.pow_add,hv,←Nat.mul_assoc 27,Nat.mul_add,Nat.mul_one,Nat.mul_add,←ha n,
    Nat.mul_left_comm (27*9^n) (2^(m+3)),←Nat.mul_assoc (2^54) (2^(m+3)),←Nat.pow_add,
    show 54+(m+3)=m+57 by omega] at hh
  omega

theorem saltos_y (n m J : Nat) :
    ∃ l v, m+57+l≤Dirigir.cota J (m+57) ∧ v<2^l ∧ ∀ t,
      let y := Y (n+2^m*(v+2^l*t))
      ∀ i, i≤J → iterar (m+57+l) y=iterar (m+57+l) (destino y i) := by
  have ho : (27*9^n)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod]; simp
  obtain ⟨L,w,hh,hb,hw,he⟩ := Dirigir.todos (Y n) (m+57) J _ ho
  obtain ⟨v,hv,ht⟩ := logaritmo (m:=m) hw
  refine ⟨L-(m+57),v,by omega,hv,?_⟩
  intro t y
  obtain ⟨q,hq⟩ := ht t
  unfold y
  rw [traslado_y hq,Nat.add_sub_of_le hh]
  exact he q

theorem a_z (n : Nat) : iterar 54 (Y n)=Z (32+2*n) := by
  have hf := (cortes (t:=9^n) (show Fila 16180 54 32 1 36 by decide +kernel)
    (Nat.pow_pos (by decide))).1
  change iterar 54 (Y n)=Sitio 1 32 (9^n) at hf
  rw [hf]
  unfold Sitio Z
  rw [Nat.pow_add,Nat.pow_mul]

#print axioms en_p
#print axioms saltos_y
#print axioms a_z

theorem anidar_y (n m l v w r t : Nat) :
    n+2^m*(v+2^l*(w+2^r*t)) =
      n+2^m*v+2^(m+l)*(w+2^r*t) := by
  rw [Nat.pow_add,Nat.mul_assoc (2^m) (2^l),Nat.mul_add (2^m) v,Nat.add_assoc]

theorem cota_mono (J : Nat) {x y : Nat} (h : x≤y) : Dirigir.cota J x≤Dirigir.cota J y := by
  induction J with
  | zero => exact h
  | succ J ih => rw [Dirigir.cota,Dirigir.cota]; omega

def Comun (j D J h : Nat) :=
  let b := 32+2*j
  ∃ y, (∀ i, i≤J → iterar (54+h) (destino (Y j) i)=y) ∧
    ∀ d, d≤D →
      iterar h (Z (b+d))=y ∧
      iterar (b+d+h) (M (b+d))=y ∧ iterar (b+d+4+h) (X (b+d+4))=y

theorem vertice (n m D J : Nat) :
    ∃ l v, m+57+l≤Dirigir.cota J (coste D m+57) ∧ v<2^l ∧ ∀ t,
      Comun (n+2^m*(v+2^l*t)) D J (m+3+l) := by
  obtain ⟨l,v,hl,hv,he⟩ := juntos (32+2*n) m D
  obtain ⟨r,w,hr,hw,hs⟩ := saltos_y (n+2^m*v) (m+l) J
  refine ⟨l+r,v+2^l*w,?_,?_,?_⟩
  · have := cota_mono J (Nat.add_le_add_right hl 57)
    omega
  · have ht := Nat.mul_le_mul_left (2^l) (show w+1≤2^r from hw)
    rw [Nat.mul_succ] at ht
    rw [Nat.pow_add]
    omega
  intro t
  let j := n+2^m*(v+2^l*(w+2^r*t))
  have hj : n+2^m*(v+2^l*w+2^(l+r)*t)=j := by
    unfold j
    rw [Nat.pow_add,Nat.mul_assoc (2^l),Nat.add_assoc v,←Nat.mul_add]
  rw [hj]
  refine ⟨iterar (m+3+(l+r)) (Z (32+2*j)),?_,?_⟩
  · intro i hi
    have ht := hs t i hi
    rw [←anidar_y,show m+l+57+r=54+(m+3+(l+r)) by omega] at ht
    have hy : iterar (54+(m+3+(l+r))) (Y j)=iterar (m+3+(l+r)) (Z (32+2*j)) := by
      rw [sumar,a_z]
    exact ht.symm.trans hy
  intro d hd
  have hu := he (w+2^r*t) d hd
  rw [show 32+2*n+2*(2^m*(v+2^l*(w+2^r*t)))=32+2*j by unfold j; omega] at hu
  have hz : iterar (m+3+(l+r)) (Z (32+2*j+d))=iterar (m+3+(l+r)) (Z (32+2*j)) := by
    rw [←Nat.add_assoc (m+3),sumar,sumar (m+3+l) r (Z (32+2*j)),hu]
  exact ⟨hz,by rw [sumar,cima,hz],by rw [sumar,cima88 (by omega),Nat.add_sub_cancel,hz]⟩

#print axioms vertice
end PruebaM
