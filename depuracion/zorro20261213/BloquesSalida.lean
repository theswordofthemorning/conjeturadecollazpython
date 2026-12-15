/- Un par y tres impares. La coordenada 11(x+1)+27 multiplica por
   27/16. Se puede exigir cualquier número finito de estos bloques. -/
import SumaSalida
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

theorem bloqueSalida {x b : Nat} (a : 11*(x+1)+27=16*b) :
    x%2=0 ∧ peso 4 x=3 ∧ 11*(iterar 4 x+1)+27=27*b := by
  have e : x%2=0 := by omega
  have f : 2*T x=x := by unfold T; rw [if_pos e]; omega
  have q : T x+1=2^3*((T x+1)/8) := by omega
  have v := unos q
  rw [iterar,peso,pesoUnos (show 2^3 ∣ T x+1 from ⟨_,q⟩)]
  exact ⟨e,by omega,by omega⟩

theorem bloquesSalida {E x b : Nat} (a : 11*(x+1)+27=2^(4*E)*b) :
    peso (4*E) x=3*E ∧ 11*(iterar (4*E) x+1)+27=3^(3*E)*b := by
  induction E generalizing x b with
  | zero => simp only [Nat.mul_zero,iterar,peso,Nat.pow_zero,Nat.one_mul] at a ⊢; exact ⟨trivial,a⟩
  | succ E ih =>
    rw [show 4*(E+1)=4+4*E by omega,Nat.pow_add,Nat.mul_assoc] at a
    have u := bloqueSalida a
    have z : 11*(iterar 4 x+1)+27=2^(4*E)*(27*b) := by
      rw [u.2.2]
      ac_rfl
    have g := ih z
    rw [show 4*(E+1)=4+4*E by omega,sumaPesos,Salidas.sumar,u.2.1,g.1,g.2,
        show 3*(E+1)=3*E+3 by omega,Nat.pow_add 3 _ 3,Nat.mul_assoc]
    exact ⟨by omega,rfl⟩

theorem sumaBloques {E x b : Nat} (a : 11*(x+1)+27=2^(4*E)*b) :
    11*sumaSalida (4*E) x+27*2^(4*E)=27*3^(3*E) ∧
    sumaSalida (4*E) x<3^(peso (4*E) x+1) := by
  obtain ⟨u,z⟩ := bloquesSalida a
  have c := datosSuma (4*E) x
  rw [u] at c
  have g := Nat.mul_left_comm 11 (2^(4*E)) (iterar (4*E) x+1)
  rw [c,Nat.mul_add 11,Nat.mul_left_comm 11 (3^(3*E))] at g
  have d := congrArg (fun t => 2^(4*E)*t) z
  rw [Nat.mul_add,Nat.mul_left_comm _ (3^(3*E)),←a,Nat.mul_add (3^(3*E)),Nat.mul_comm _ 27,
      Nat.mul_comm (3^(3*E)) 27] at d
  rw [u,Nat.pow_succ]
  have := Nat.two_pow_pos (4*E)
  constructor <;> omega

theorem buscarBloques (r s E K : Nat) :
    ∃ n q b, K<n ∧ n%589824=r%589824 ∧ iterar 16 n+1=2^s*q ∧
      11*(3^s*q)+27=2^(4*E)*b := by
  let p := peso 16 r+2
  let A := iterar 16 r+1+3^p*(K+1)
  obtain ⟨u,v,e⟩ := ajustar A 0 (3^p) s (imparTres _)
  rw [Nat.zero_add] at e
  obtain ⟨j,b,g⟩ := ajustar (11*(3^s*v)+27) 0 (11*3^(s+p)) (4*E)
    (by rw [Nat.mul_mod,imparTres])
  let n := r+9*2^16*(K+1+u+2^s*j)
  let q := v+3^p*j
  have y : iterar 16 n+1=2^s*q := by
    unfold n q
    rw [(alzarNueve 16 r _).1]
    change iterar 16 r+3^p*(K+1+u+2^s*j)+1=_
    rw [Nat.mul_add,Nat.mul_add _ (K+1),Nat.mul_add (2^s) v,
        show 3^p*(2^s*j)=2^s*(3^p*j) by ac_rfl]
    unfold A at e
    omega
  refine ⟨n,q,b,by unfold n; omega,by unfold n; omega,y,?_⟩
  unfold q
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add]
  rw [Nat.mul_assoc 11] at g
  omega

#print axioms bloqueSalida
#print axioms bloquesSalida
#print axioms sumaBloques
#print axioms buscarBloques
end RamaImpar
