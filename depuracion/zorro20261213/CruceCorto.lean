/- Corrección de los dos descartes y de la apertura de un dígito.
   El cociente q se comparte de principio a fin. -/
import CasosCortos
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

theorem restaModulo {A M x y D : Nat} (b : Nat.Coprime M A)
    (h : (A*x+D)%M=(A*y+D)%M) : M ∣ x-y := by
  obtain ⟨i,j,f⟩ := Nat.mod_eq_mod_iff.mp h
  have g : M ∣ j*M-i*M :=
    Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  rw [show j*M-i*M=A*x-A*y by omega,←Nat.mul_sub] at g
  exact b.dvd_of_dvd_mul_left g

theorem cancelaModulo {A M x y D : Nat} (b : Nat.Coprime M A)
    (h : (A*x+D)%M=(A*y+D)%M) : x%M=y%M := by
  obtain ⟨i,f⟩ := restaModulo b h
  obtain ⟨j,g⟩ := restaModulo b h.symm
  exact Nat.mod_eq_mod_iff.mpr ⟨j,i,by rw [Nat.mul_comm j,Nat.mul_comm i]; omega⟩

theorem descartaOrigen {s g r n t : Nat} (u : 11≤peso 16 n) (l : g≤11)
    (x : iterar 16 n+1=2^s*(r+3^g*t)) (c : origenCorto s g r=true) : False := by
  unfold origenCorto at c
  dsimp only at c
  rw [Bool.and_eq_true,beq_iff_eq] at c
  let z := (2^s*r+3^g-1)%3^g
  have f : (iterar 16 n+1)%3^g=(z+1)%3^g := by
    rw [c.1,x,Nat.mul_add,Nat.mul_left_comm (2^s) (3^g),Nat.add_mul_mod_self_left]
  have v : iterar 16 n%3^g=z%3^g :=
    cancelaModulo (A:=1) (D:=1) (by simp) (by simpa using f)
  have q := Nat.mod_add_div (iterar 16 n) (3^g)
  rw [v,show z%3^g=z by unfold z; exact Nat.mod_mod _ _] at q
  exact leeImposible c.2 q.symm (by omega) (by omega)

theorem descartaCaso {s E i a g r t j m : Nat} (c : casoCorto s E i a g r=true)
    (u : j≤peso j m+(E+6))
    (b : 2^j*3^(12+s+(3*E+i))≤3^(peso j m)*2^(16+s+(4*E+i+1)))
    (x : 2^(4*E+i+1)*11*iterar j m+2^(4*E+i+1)*(3*marca i+11*(3-a))=
      3^(3*E+i+1)*(11*(3^s*(r+3^(g)*t))+27)) : False := by
  let h := 4*E+i+1
  let k := s+(3*E+i)+1+g
  let D := 2^h*(3*marca i+11*(3-a))
  let R := 3^(3*E+i+1)*(11*(3^s*r)+27)
  let y := residuoY h D R (3^k)
  have chk : (2^h*11*y+D)%3^k=R%3^k ∧
      seco (k+E+7) y k (E+6) (3^(12+s+(3*E+i))) (2^(16+s+h))=true := by
    unfold casoCorto at c
    dsimp only at c
    rw [Bool.and_eq_true,beq_iff_eq] at c
    exact c
  have eq : 2^h*11*iterar j m+D=R+3^k*(11*t) := by
    unfold D h R k
    rw [x,Nat.mul_add (3^s),Nat.mul_add 11,Nat.add_right_comm _ _ 27,
        Nat.mul_add (3^(3*E+i+1)),show s+(3*E+i)+1+g=3*E+i+1+s+g by omega,
        Nat.pow_add 3 _ g,Nat.pow_add 3 _ s]
    ac_rfl
  have co : Nat.Coprime (3^k) (2^h*11) := Nat.Coprime.pow_left _
    (Nat.Coprime.mul_right ((show Nat.Coprime 3 2 by decide).pow_right _) (by decide))
  have l : iterar j m%3^k=y%3^k := by
    apply cancelaModulo (D:=D) co
    rw [eq,Nat.add_mul_mod_self_left,chk.1]
  have q := Nat.mod_add_div (iterar j m) (3^k)
  rw [l,show y%3^k=y by unfold y residuoY; exact Nat.mod_mod _ _] at q
  exact secoCorrecto chk.2 q.symm u b

#print axioms descartaOrigen
#print axioms descartaCaso
end RamaImpar
