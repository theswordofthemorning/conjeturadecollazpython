/- Precios en cifras cambiadas. Una cadena de dos aristas admite una
   corrección de una cifra. El alcance de 351 usa la marca anterior. -/
import ReservaFija
import RetornoCuatro
import OchoOnce
namespace Franjas.Reserva
open Retorno Intermedias
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 10000

open scoped Classical
theorem unaLectura {n j : Nat} {E : Bits} (b : j+1<n) (u : E j) (v : E (j+1))
    (x : Bits) : ∃ y : Bits, Sube n E y ∧
      ∀ k, k≠(if x (j+1) then j else j+2) → (y k ↔ x k) := by
  by_cases h : x (j+1)
  · refine ⟨fun k => k≠j ∧ x k, ⟨j,by omega,u,by simp,by simp [h]⟩, ?_⟩
    intro k a
    simp [h] at a
    simp [a]
  · refine ⟨fun k => k=j+2 ∨ x k, ⟨j+1,b,v,by simp [h],by simp⟩, ?_⟩
    intro k a
    simp [h] at a
    simp [a]

theorem dosNecesarios {n : Nat} {E : Bits}
    (sin : ∀ j, j+1<n → E j → ¬E (j+1)) :
    ∃ x : Bits, ∀ y : Bits, Sube n E y →
    ∃ j, j<n ∧ x j ∧ ¬y j ∧ ¬x (j+1) ∧ y (j+1) := by
  refine ⟨fun k => k<n ∧ E k, ?_⟩
  rintro y ⟨j,b,e,u,v⟩
  exact ⟨j,b,⟨b,e⟩,u,fun w => sin j w.1 e w.2,v⟩

def Baja (h p : Nat) := 3*2^h<2*3^p ∧ 32*3^p<51*2^h

theorem triple (k p : Nat) :
    Retorno.Marca (k+16) (p+10) ↔
    BandaCuatro k p ∧ Baja (k+8) (p+5) ∧ Baja (k+16) (p+10) := by
  simp only [Retorno.Marca,BandaCuatro,Baja,Nat.pow_add,Nat.mul_comm (3^p) (3^5),
    Nat.mul_comm (3^p) (3^10),Nat.mul_comm (2^k) (2^8),
    Nat.mul_comm (2^k) (2^16),← Nat.mul_assoc]
  omega

theorem diecinueve {k p : Nat} (m : Retorno.Marca k p) :
    BandaCuatro (k+11) (p+7) ∧ BandaCuatro (k+19) (p+12) := by
  simp only [Retorno.Marca,BandaCuatro,Nat.pow_add,Nat.mul_comm (3^p) (3^7),
    Nat.mul_comm (3^p) (3^12),Nat.mul_comm (2^k) (2^11),
    Nat.mul_comm (2^k) (2^19),← Nat.mul_assoc] at *
  omega

theorem disjuntas {i a p : Nat} (u : 2^i<3^a ∧ 2*3^a<3*2^i)
    (v : BandaCuatro i p) : False := by
  unfold BandaCuatro at v
  by_cases e : p≤a
  · have := Nat.pow_le_pow_right (by decide : 0<3) e
    omega
  have t := Nat.pow_le_pow_right (by decide : 0<3) (by omega : a+1≤p)
  rw [Nat.pow_succ] at t
  omega

theorem ventana {i : Nat} (a : 189≤i) :
    ∃ h p, Retorno.Marca h p ∧ 169≤h ∧ 10≤p ∧ h+20≤i ∧ i≤h+336 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  clear a
  induction k with
  | zero => exact ⟨169,107,by unfold Retorno.Marca; decide +kernel,by decide,by decide,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨h,p,m,b,c,d,e⟩ := ih
    by_cases w : 189+k<h+336
    · exact ⟨h,p,m,by omega,by omega,by omega,by omega⟩
    rcases Retorno.siguiente m with r|r|r
    all_goals exact ⟨_,_,r,by omega,by omega,by omega,by omega⟩

theorem alcance {i a : Nat} (ini : 188≤i) (u : 2^i<3^a ∧ 2*3^a<3*2^i) :
    ∃ k p, 85<k ∧ i≤k+351 ∧ k+35<i ∧
      BandaCuatro k p ∧ Baja (k+8) (p+5) ∧ Baja (k+16) (p+10) ∧
      BandaCuatro (k+27) (p+17) ∧ BandaCuatro (k+35) (p+22) := by
  have l : 189≤i := by
    by_cases eq : i=188
    · subst i
      exact False.elim (disjuntas u (by unfold BandaCuatro; decide +kernel : BandaCuatro 188 119))
    omega
  have aux : ∃ h p, Retorno.Marca h p ∧ 169≤h ∧ 10≤p ∧ h+20≤i ∧ i≤h+335 := by
    obtain ⟨h,p,m,b,c,d,e⟩ := ventana l
    by_cases w : i<h+336
    · exact ⟨h,p,m,by omega,by omega,by omega,by omega⟩
    rcases Retorno.siguiente m with r|r|r
    · exact ⟨_,_,r,by omega,by omega,by omega,by omega⟩
    · exact ⟨_,_,r,by omega,by omega,by omega,by omega⟩
    have eq : i=h+317+19 := by omega
    rw [eq] at u
    exact False.elim (disjuntas u (diecinueve r).2)
  obtain ⟨h,p,m,b,c,d,e⟩ := aux
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 16≤h)
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le c
  rw [Nat.add_comm] at hk hq
  rw [hk,hq] at m
  obtain ⟨s,t,r⟩ := (triple k q).mp m
  exact ⟨k,q,by omega,by omega,by omega,s,t,r,diecinueve m⟩

theorem extremo {k p : Nat} (a : 4804≤k+350) (b : k+35<4804)
    (m : Retorno.Marca (k+16) p) : False := by
  have := Retorno.unica (by omega : 4469<k+16) (by omega) m
  omega

theorem caso : 2^4804<3^3031 ∧ 16*3^3031<17*2^4804 ∧
    Retorno.Marca (4453+16) (2810+10) := by unfold Retorno.Marca; decide +kernel

#print axioms unaLectura
#print axioms dosNecesarios
#print axioms triple
#print axioms alcance
#print axioms extremo
#print axioms caso
end Franjas.Reserva
