/- Una cota de saltos independiente para cada rama de R. -/
import VecindadMersenne
namespace CotaRama
open Salidas Copa TresUnos SieteRelojes SaltoTrece

theorem concatenar (x i j : Nat) : destino (destino x i) j=destino x (i+j) := by
  have hh := escala (destino x i) j
  rw [escala x i,←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm j,←escala] at hh
  omega

def Tramo (x i D : Nat) :=
  ∀ j, j≤D → Junta (destino x i) (destino x (i+j))

def Puente (x i D : Nat) :=
  ∃ d, 1≤d ∧ d≤D ∧ Junta (destino x i) (destino x (i+d))

theorem avanzar (x i : Nat) : ∃ q, 9^i=1+8*q ∧ destino x i=x+2*((4*x+1)*q) := by
  obtain ⟨q,hq⟩ := PruebaM.factor 0 i
  rw [Nat.pow_zero,Nat.one_mul,show 2^(0+3)=8 by decide] at hq
  have hh := escala x i
  rw [hq,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm q] at hh
  exact ⟨q,hq,by omega⟩

theorem conjunto (x D : Nat) :
    ∃ i, i<2^(Dirigir.cota D 1) ∧ Tramo x i D := by
  obtain ⟨L,w,hl,hb,hw,he⟩ := Dirigir.todos x 1 D (4*x+1) (by omega)
  obtain ⟨i,hi,h⟩ := PruebaM.logaritmo (m:=0) hw
  obtain ⟨q,hq⟩ := h 0
  rw [Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero,show 2^(0+3)=8 by decide] at hq
  obtain ⟨u,hu,hv⟩ := avanzar x i
  rw [show u=w+2^(L-1)*q by omega] at hv
  refine ⟨i,Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  intro j hj
  rw [←concatenar,hv]
  exact ⟨L,L,he q j hj⟩

theorem anterior {x i D : Nat} (hp : Puente x i D) (hb : Tramo x (i+1) D) :
    Tramo x i D := by
  obtain ⟨d,hd,hu,he⟩ := hp
  have hg := hb (d-1) (by omega)
  rw [show i+1+(d-1)=i+d by omega] at hg
  have h1 := trans he (vuelta hg)
  intro j hj
  cases j with
  | zero => exact ⟨0,0,rfl⟩
  | succ j =>
    rw [show i+(j+1)=i+1+j by omega]
    exact trans h1 (hb _ (by omega))

theorem volver {x i D : Nat} (hp : ∀ l, l<i → Puente x l D) (hb : Tramo x i D) :
    Tramo x 0 D := by
  induction i with
  | zero => exact hb
  | succ i ih =>
    exact ih (fun l hl => hp l (by omega)) (anterior (hp i (by omega)) hb)

def Rama (x : Nat) := ∃ D, 1≤D ∧ ∀ i, i<2^(Dirigir.cota D 1) → Puente x i D

theorem primero {x : Nat} (h : Rama x) : Junta x (destino x 1) := by
  obtain ⟨D,hD,hp⟩ := h
  obtain ⟨i,hi,hb⟩ := conjunto x D
  have he := volver (fun l hl => hp l (Nat.lt_trans hl hi)) hb 1 hD
  rw [Dirigir.destino_cero,Nat.zero_add] at he
  exact he

#print axioms conjunto
#print axioms primero


theorem familia (k i : Nat) : ∃ l, destino (P k) i=P l := by
  induction i with
  | zero => exact ⟨k,Dirigir.destino_cero _⟩
  | succ i ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨9*l+6,by rw [←concatenar,hl,Veinte.siguienteP]⟩

theorem comun {x y : Nat} (hx : Llega x) (hy : Llega y) : Junta x y := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨i,j,hi.trans hj.symm⟩

theorem equivalencia : (∀ x, 0<x → Llega x) ↔ ∀ k, Rama (P k) := by
  constructor
  · intro h k
    refine ⟨1,by decide,?_⟩
    intro i _
    obtain ⟨u,hu⟩ := familia k i
    obtain ⟨v,hv⟩ := familia k (i+1)
    exact ⟨1,by decide,by decide,comun (h _ (by rw [hu]; unfold P; omega))
      (h _ (by rw [hv]; unfold P; omega))⟩
  intro h
  exact Veinte.criterio.mpr fun k => ⟨1,by decide,by decide,primero (h k)⟩

#print axioms equivalencia
end CotaRama
