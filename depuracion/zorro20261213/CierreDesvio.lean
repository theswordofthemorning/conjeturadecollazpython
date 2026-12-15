/- Un árbol finito en el desplazamiento excluye los dos derechos.
   La prueba vale para todo origen compatible con la divisibilidad. -/
import CuentaBloque
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3500000
attribute [local irreducible] iterar peso T

def cierraDesvio : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_ => false
  | k+1,d,c,w,e =>
    if 2^c*3^e*d<11*3^c then true
    else c != 0 && decide (2^(w+e)<3^w) &&
      (d%3==1 || ((e==0 || cierraDesvio k (2*d+11) c w (e-1)) &&
        (d%3 != 0 || cierraDesvio k (2*d/3) (c-1) (w-1) e)))

theorem cierraCorrecto {k d c w e j m : Nat} (cert : cierraDesvio k d c w e=true)
    (q : CuentaBloque j m w e) (l : c≤w) (fd : FueraBloque d)
    (hz : 3^c ∣ 11*(iterar j m+1)+d) : False := by
  induction k generalizing j d c w e with
  | zero => simp [cierraDesvio] at cert
  | succ k ih =>
    rw [cierraDesvio,if_neg (Nat.not_lt_of_ge (cotaCuenta q l fd hz))] at cert
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at cert
    obtain ⟨⟨hc,b⟩,r⟩ := cert
    have u := ceroCuenta q b
    obtain ⟨t,f⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 1≤c by omega)) hz
    rw [Nat.pow_one] at f
    rcases r with g|⟨par,impar⟩
    · have := sinTres u; omega
    cases j with
    | zero => simp [peso] at u
    | succ j =>
      rw [(ultimo j m).1] at hz f
      rcases marcha (iterar j m) with ⟨a,x⟩|⟨a,x⟩
      · obtain ⟨h,i⟩ := cuentaPar q a
        apply ih (par.resolve_left (by omega)) i l
        · unfold FueraBloque at *; omega
        · rw [show 11*(iterar j m+1)+(2*d+11)=2*(11*(T (iterar j m)+1)+d) by omega]
          exact Nat.dvd_mul_left_of_dvd hz _
      · obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show w≠0 by omega)
        have v := cuentaImpar q a
        have h := impar.resolve_left (by omega)
        rw [Nat.succ_eq_add_one,Nat.add_sub_cancel] at h
        apply ih h v (by omega)
        · unfold FueraBloque at *; omega
        · obtain ⟨t,g⟩ := hz
          rw [show c=c-1+1 by omega,Nat.pow_succ',Nat.mul_assoc] at g
          exact ⟨2*t,by rw [Nat.mul_left_comm]; omega⟩

def pruebaDos (E i d : Nat) : Bool :=
  let c := 3*E+i+2
  let w := 13+3*E+i
  let e := E+6
  cierraDesvio (c+e+1) (3*d) c w e && cierraDesvio (c+e+1) (3*d+11) c w e

def pruebaCuatro (E : Nat) : Bool :=
  pruebaDos E 0 8 && pruebaDos E 1 12 && pruebaDos E 2 18 && pruebaDos E 3 27

#print axioms cierraCorrecto
end RamaImpar
