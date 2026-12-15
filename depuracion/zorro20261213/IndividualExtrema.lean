/- Equivalencia para todo origen desde 378, incluidos los representantes
   iniciales de las clases. -/
import OrdenCuarentaDos
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5200000
attribute [local irreducible] iterar peso T

theorem individual {n m H : Nat} (p : 378≤n) (l : H≤42) :
    Forzada n m H ↔ Serie n m H := by
  constructor
  · intro f t
    have s (i : Nat) (v : i≤H) := origenEnPie f v
    obtain ⟨q,r,d,c,a,b⟩ := f
    have e := Tardia.exponente a rfl
    have g : Alcanza H (peso H (n+9*2^H*t)+2) (iterar H (n+9*2^H*t))
        (m+2^(H+3)*t) (H+3) := by
      unfold Alcanza
      rw [(alzarNueve H n t).1,(alzarNueve H n t).2,(alzar _ _ _).1,(alzar _ _ _).2,
          a.1,e]
      exact ⟨rfl,Nat.le_refl _,by simpa only [e] using a.2.2⟩
    refine ⟨by omega,?_,subeF (by omega) d _,?_,g,?_⟩
    · rw [Nat.pow_add,Nat.mul_right_comm (2^H) (2^3),Nat.mul_comm (2^H*t) (2^3),
          Nat.mul_assoc 9]
      omega
    · intro i u y
      obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt u)
      have k : n+9*2^H*t=n+9*2^i*(2^j*t) := by rw [h,Nat.pow_add]; ac_rfl
      rw [k,directaListo (by omega : 0<n+9*2^i*(2^j*t)),
        (alzarNueve _ _ _).1,(alzarNueve _ _ _).2] at y
      obtain ⟨z,J,_,z1,v⟩ := y
      obtain ⟨m1,r1,r2,v1,_⟩ := recupera p (by omega) (fun i a => s i (by omega)) z1 v
      exact c i u (daDirecta ⟨m1,J,r1,r2,v1⟩)
    · intro z j _ z1 v
      rw [(alzarNueve _ _ _).1,(alzarNueve _ _ _).2] at v
      obtain ⟨m1,r1,r2,v1,w⟩ := recupera p l s z1 v
      obtain ⟨rfl,rfl⟩ := b m1 j r1 r2 v1
      rw [e,Nat.sub_self,Nat.pow_zero,Nat.mul_one] at w
      exact ⟨w,rfl⟩
  · intro v
    simpa using v 0

#print axioms individual
end RamaImpar.Extremos
