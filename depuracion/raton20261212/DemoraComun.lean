/- En cada rama hay reuniones de plazo finito arbitrariamente tardías. -/
import RamaVeinte

namespace Libres
open Salidas SieteRelojes

def Juntos (y L D : Nat) :=
  ∀ d, d≤D → iterar L y=iterar L (destino y d)

theorem clase {h A : Nat} (hh : h=1 ∨ h=2) (ha : 0<A) (D : Nat) :
    ∃ L r, A≤L ∧ L≤Dirigir.cota D A ∧ r<2^L ∧ 2^A ∣ r+h ∧
      ∀ z, Juntos (r+2^L*z) L D := by
  have ht : 2≤2^A := Nat.pow_le_pow_right (by decide : 1≤2) ha
  let x := 2^A-h
  obtain ⟨L,w,hl,hb,hw,he⟩ := Dirigir.todos x A D 1 (by decide)
  refine ⟨L,x+2^A*w,hl,hb,?_,⟨w+1,?_⟩,?_⟩
  · have hu := Nat.mul_le_mul_left (2^A) (show w+1≤2^(L-A) by omega)
    rw [Nat.mul_succ,←Nat.pow_add,Nat.add_sub_of_le hl] at hu
    unfold x
    omega
  · rw [Nat.mul_succ]
    unfold x
    omega
  intro z
  have hs := he z
  dsimp only at hs
  rw [Nat.one_mul,Nat.mul_add,←Nat.mul_assoc (2^A),←Nat.pow_add,
      Nat.add_sub_of_le hl,←Nat.add_assoc] at hs
  exact hs

theorem alcanzar {x r L : Nat} (hl : 0<L) (hr : r<2^L) (he : x%2=r%2) :
    ∃ i z, i<2^(L-1) ∧ destino x i=r+2^L*z := by
  have hb : 4*r+1<2^(L-1+3) := by
    rw [show L-1+3=L+2 by omega,Nat.pow_add]
    omega
  obtain ⟨i,z,hi,hz⟩ := Banda.acotado (w:=4*x+1) (by omega) (by omega) hb
  rw [←escala,show L-1+3=L+2 by omega,Nat.pow_add,Nat.mul_right_comm (2^L)] at hz
  exact ⟨i,z,hi,by omega⟩

theorem tardios (x A D : Nat) (ha : 0<A) (hd : 0<D) :
    ∃ L, A<L ∧ L≤Dirigir.cota D A ∧ ∀ N, A+1≤N →
      ∃ n, N≤n ∧ n<N+2^(L-1) ∧ Demora (destino x n) A ∧ Juntos (destino x n) L D := by
  let h := if x%2=0 then 2 else 1
  have hh : h=1 ∨ h=2 := by unfold h; split <;> omega
  obtain ⟨L,r,hl,hb,hr,⟨w,hw⟩,he⟩ := clase hh ha D
  have todo (N : Nat) (hn : A+1≤N) :
      ∃ n, N≤n ∧ n<N+2^(L-1) ∧ Demora (destino x n) A ∧ Juntos (destino x n) L D := by
    have hpar : destino x N%2=r%2 := by
      obtain ⟨q,_,hq⟩ := CotaRama.avanzar x N
      rw [show A=A-1+1 by omega,Nat.pow_succ',Nat.mul_assoc] at hw
      unfold h at hw
      split at hw <;> omega
    obtain ⟨i,z,hi,hz⟩ := alcanzar (by omega : 0<L) hr hpar
    rw [CotaRama.concatenar] at hz
    refine ⟨N+i,by omega,by omega,altura hh ?_ ?_,by rw [hz]; exact he z⟩
    · have ht := creceR (destino x (N+i-(A+1))) A
      rw [CotaRama.concatenar,Nat.sub_add_cancel (by omega : A+1≤N+i)] at ht
      exact ht
    · rw [hz,Nat.add_right_comm]
      apply Nat.dvd_add
      · exact ⟨w,hw⟩
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 hl) z
  refine ⟨L,?_,hb,todo⟩
  obtain ⟨n,_,_,hf,hg⟩ := todo (A+1) (by omega)
  exact Nat.lt_of_not_ge fun hu => hf 1 (by decide) L L hu hu (hg 1 hd)

#print axioms clase
#print axioms tardios
end Libres
