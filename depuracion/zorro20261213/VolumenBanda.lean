/- Dos bits adicionales para el balotaje del regreso. -/
import BandaMinimos
namespace VolumenBanda
open BinomioExcursion BinomialesCaida DobleBalota BalotaRegreso
variable {h H i n w k l E : Nat}

theorem reserva (g : 4194304≤h) (f : i=39*h/100)
    (e : i+3+k=h) (u : 4194304*H≤23*h) :
    2*H+5+(exponente h+2+5)≤izquierda (i-16)+derecha k := by
  unfold izquierda derecha exponente
  omega

theorem quitar (p : 32*n≤39*w+7) (q : 7*l≤3*(k+1))
    (d : 8*(2^(E+2+1)+2^(E+2)+2^(E+2))≤elegir n w*elegir k l) :
    2^(E+1)+2^E+2^E≤comunes n w*buenas k l := by
  have t := Nat.le_trans d (Nat.mul_le_mul (cantidad p) (cuarto q))
  rw [Nat.mul_mul_mul_comm 8 _ 4,Nat.pow_succ,Nat.pow_add] at t
  rw [Nat.pow_succ]
  omega

theorem volumen (g : 4194304≤h) (f : i=39*h/100)
    (e : i+3+k=h) (u : 4194304*H≤23*h) (v : h+1≤2^H)
    (a : 32*(i-16)≤39*w+7) (b : 16000*w≤13201*(i-16))
    (c : 80441*k≤200000*l) (d : 2*l≤k) (y : l=(80441*k+199999)/200000) :
    2^(exponente h+1)+2^exponente h+2^exponente h≤comunes (i-16) w*buenas k l :=
  quitar a (by omega) (producto (centro (by omega) b) (regreso d c)
    (by omega) (by omega) (reserva g f e u))

end VolumenBanda
#print axioms VolumenBanda.reserva
#print axioms VolumenBanda.quitar
#print axioms VolumenBanda.volumen
