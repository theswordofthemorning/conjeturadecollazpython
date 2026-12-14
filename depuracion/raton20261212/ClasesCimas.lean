/- Traducir el residuo de la cima al exponente impar mayor. -/
import RelojCimas

namespace PodaM
open PruebaM Salidas

theorem periodo (c : Nat) (ho : c%2=1) :
    3^c%2^33=9^((c/2)%2^30)*3%2^33 := by
  conv => lhs; rw [show c=2*(c/2)+1 by omega,Nat.pow_succ,Nat.pow_mul]
  change 9^(c/2)*3%2^33=_
  exact Banda.periodo 3 (c/2) 30

theorem clase {c w a : Nat} (ho : c%2=1) (ha : a<2^30)
    (he : Retiro.potencia (2^33) a*3%2^33=8*w+3) :
    Z c/8%2^30=w ↔ (c+14)%2^31=(2*a+15)%2^31 := by
  rw [Retiro.potencia_mod,Nat.mul_mod,Nat.mod_mod,←Nat.mul_mod] at he
  have hr := periodo c ho
  have hz := resto_cima ho
  have hs := suma_uno c
  have hx : 3^c%2^33=8*(Z c/8%2^30)+3 := by omega
  have hi : c/2%2^30<2^30 := Nat.mod_lt _ (by decide)
  constructor
  · intro h
    rw [h,←he] at hx
    have := Retiro.unicos (w:=3) (by decide) hi ha (hr.symm.trans hx)
    omega
  intro h
  have heq : c/2%2^30=a := by omega
  rw [heq,he] at hr
  omega

#print axioms clase
end PodaM
