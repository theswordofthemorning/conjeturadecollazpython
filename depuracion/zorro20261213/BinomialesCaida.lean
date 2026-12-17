/- Instanciación de las dos cotas en la misma octava. -/
import EntropiaEntera
namespace BinomialesCaida
set_option exponentiation.threshold 200000
set_option maxHeartbeats 1000000
open BinomioExcursion
variable {n w k l h H i E : Nat}

def izquierda (n : Nat) := 10702*(n+1)/16000
def derecha (k : Nat) := 194445*(k+1)/200000
def exponente (h : Nat) := (8539*h+9999)/10000

theorem centro (g : n≤2*w) (u : 16000*w≤13201*n) :
    2^(izquierda n)≤8*((n+1)*elegir n w) := by
  have c : 2^10702*13201^13201*2799^2799<(13201+2799)^(13201+2799) :=
    MargenesDoble.sube
  have t := EntropiaEntera.cota (by decide : 0<2799) (by decide : 2799≤13201)
    g (by omega) c (Nat.div_mul_le_self (10702*(n+1)) 16000)
  unfold izquierda
  omega

theorem regreso (g : 2*l≤k) (u : 80441*k≤200000*l) :
    2^(derecha k)≤4*((k+1)*elegir k l) := by
  have c : 2^194445*119559^119559*80441^80441<(119559+80441)^(119559+80441) := by
    rw [Nat.mul_right_comm]
    exact MargenesDoble.baja
  have t := EntropiaEntera.cota (by decide : 0<80441) (by decide : 80441≤119559)
    (by omega : k≤2*(k-l)) (by omega) c (Nat.div_mul_le_self (194445*(k+1)) 200000)
  rw [MasaBinomial.simetria (by omega : l≤k)] at t
  unfold derecha
  omega

theorem reserva (g : 4194304≤h) (f : i=39*h/100)
    (e : i+3+k=h) (u : 4194304*H≤23*h) :
    2*H+5+(exponente h+5)≤izquierda (i-16)+derecha k := by
  unfold izquierda derecha exponente
  omega

theorem producto (a : 2^(izquierda n)≤8*((n+1)*elegir n w))
    (b : 2^(derecha k)≤4*((k+1)*elegir k l))
    (v : n+1≤2^H) (z : k+1≤2^H)
    (e : 2*H+5+(E+5)≤izquierda n+derecha k) :
    8*(2^(E+1)+2^E+2^E)≤elegir n w*elegir k l := by
  have t : 2^(E+5)=8*(2^(E+1)+2^E+2^E) := by rw [Nat.pow_add,Nat.pow_succ]; omega
  rw [← t]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2*H+5) (by decide : 0<2))
  calc
    _ = 2^(2*H+5+(E+5)) := (Nat.pow_add _ _ _).symm
    _ ≤ 2^(izquierda n+derecha k) := Nat.pow_le_pow_right (by decide) e
    _ = 2^(izquierda n)*2^(derecha k) := Nat.pow_add _ _ _
    _ ≤ 8*(2^H*elegir n w)*(4*(2^H*elegir k l)) :=
      Nat.mul_le_mul (Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ v)))
        (Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ z)))
    _ = _ := by
      rw [show 2*H+5=H+H+5 by omega,Nat.pow_add,Nat.pow_add,
        show (2:Nat)^5=8*4 by decide]
      ac_rfl

theorem volumen (g : 4194304≤h) (f : i=39*h/100)
    (e : i+3+k=h) (u : 4194304*H≤23*h) (v : h+1≤2^H)
    (a : 32*(i-16)≤39*w+7) (b : 16000*w≤13201*(i-16))
    (c : 80441*k≤200000*l) (d : 2*l≤k) :
    8*(2^(exponente h+1)+2^(exponente h)+2^(exponente h))≤elegir (i-16) w*elegir k l :=
  producto (centro (by omega) b) (regreso d c) (by omega) (by omega) (reserva g f e u)

end BinomialesCaida
#print axioms BinomialesCaida.centro
#print axioms BinomialesCaida.regreso
#print axioms BinomialesCaida.reserva
#print axioms BinomialesCaida.producto
#print axioms BinomialesCaida.volumen
