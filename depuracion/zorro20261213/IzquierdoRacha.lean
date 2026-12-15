/- La disponibilidad del izquierdo al salir de una racha con s≥1
   se decide ya en el corte 17, cualquiera que sea la longitud. -/
import ExcluyeVecino
namespace RamaImpar.Dos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem margenIzquierdo {w : Nat} (b : 11≤w) (L : Nat) :
    9*2^(17+L)<3^(w+2+L) := by
  induction L with
  | zero =>
    have := Nat.pow_le_pow_right (n:=3) (by decide) (show 13≤w+2 by omega)
    rw [Nat.add_zero (w+2)]
    omega
  | succ L ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc (w+2),Nat.pow_succ,Nat.pow_succ 3]
    omega

theorem unPasoIzquierdo {n L q : Nat} (c : tresVecinos (n%589824)=true)
    (b : 11≤peso 16 n) (x : iterar 16 n+1=2^(L+1+1)*q) :
    Listo n (17+(L+1)) (peso 16 n+2+(L+1)) (3^(L+1)*q-1) ↔
      Listo n (17+L) (peso 16 n+2+L) (3^L*(2*q)-1) := by
  have v : 0<q := by cases q with
                       | zero => rw [Nat.mul_zero] at x; omega
                       | succ => omega
  have z := Nat.mul_pos (Nat.pow_pos (n:=L) (by decide : 0<3)) v
  rw [←Nat.add_assoc,←Nat.add_assoc (peso 16 n+2)]
  have y : 3*(3^L*(2*q)-1)+1=2*(3^(L+1)*q-1) := by
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^L)]
    omega
  constructor
  · rintro ⟨m,j,f,t,e,w,a⟩
    cases j with
    | zero =>
      have l := margenIzquierdo b (L+1)
      rw [←Nat.add_assoc,←Nat.add_assoc (peso 16 n+2)] at l
      rw [show peso 0 m=0 by simp [peso],Nat.sub_zero,Nat.pow_zero,Nat.one_mul] at a
      omega
    | succ j =>
      rw [(ultimo j m).1] at e
      rw [(ultimo j m).2] at w a
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ 2 (17+L)] at a
      rcases marcha (iterar j m) with ⟨u,d⟩|⟨u,d⟩
      · rw [u,Nat.add_zero (peso j m)] at a
        rw [Nat.pow_succ 2 (L+1),Nat.mul_assoc] at x
        apply False.elim
        apply excluyeVecino (m:=m) (j:=j) (g:=L+1) c b (by omega) x
          (by rw [Nat.mul_left_comm]; have := Nat.mul_pos (Nat.pow_pos (n:=L+1) (by decide : 0<3)) v; omega)
        rw [show 16+(L+1)=17+L by omega,
            show peso 16 n+(L+1)+2=peso 16 n+2+L+1 by omega]
        exact ⟨rfl,by omega,by omega⟩
      · rw [u,Nat.add_sub_add_right] at a
        exact ⟨m,j,f,t,by omega,by omega,by omega⟩
  · intro d
    have w : 3^L*(2*q)-1=2^1*(3^L*q)-1 := by rw [Nat.mul_left_comm]
    rw [w] at d
    have u := arrastrar z d
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact u

theorem desdeDiecisiete {n L q : Nat} (c : tresVecinos (n%589824)=true)
    (b : 11≤peso 16 n) (x : iterar 16 n+1=2^(L+1)*q) :
    Listo n (17+L) (peso 16 n+2+L) (3^L*q-1) ↔
      Listo n 17 (peso 16 n+2) (iterar 16 n/2) := by
  induction L generalizing q with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,show q-1=iterar 16 n/2 by omega]
  | succ L ih =>
    rw [unPasoIzquierdo c b x]
    rw [Nat.pow_succ 2 (L+1),Nat.mul_assoc] at x
    exact ih x

#print axioms unPasoIzquierdo
#print axioms desdeDiecisiete
end RamaImpar.Dos
