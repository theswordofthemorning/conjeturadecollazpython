/- Los dos extremos de todos los índices anteriores durante la racha inicial. -/
import VisitaSiete

namespace AnterioresSiete
open Salidas TresUnos EntradaMenor VisitaSiete

theorem sesenta (d q m : Nat) (f : Forma q m) : iterar d 64+m≠8*q := by
  unfold Forma at f
  match d with
  | 0 => change 64+m≠8*q; omega
  | 1 => change 32+m≠8*q; omega
  | 2 => change 16+m≠8*q; omega
  | d+3 =>
    have h := bajo (b:=8) (by unfold Bajo; omega) d
    unfold Bajo at h
    change iterar d 8+m≠8*q
    omega

theorem corto {k t j d v : Nat} (hk : k≤t) (e : 9*t+7+1=2^(j+(d+1))*v)
    (h : iterar j (81*k+64)=iterar (j+(d+1)) (9*t+7)) : False := by
  have z : iterar j (81*k+64)+1=3^j*(3^(d+1)*v) := by
    rw [h,Triangulo.racha _ _ _ e,Nat.pow_add,Nat.mul_assoc]
  obtain ⟨q,m,f,r⟩ := forma z
  let b := 2^j*(3^(d+1)*v)
  change 81*k+64+m=q*b at r
  have p : 9*t+8≤b := by
    rw [Nat.pow_add,Nat.mul_assoc] at e
    have := Nat.mul_le_mul_left (2^j) (Nat.mul_le_mul_right v
      (Nat.pow_le_pow_left (by decide : 2≤3) (d+1)))
    unfold b; omega
  have db : 3 ∣ b := by
    unfold b
    rw [Nat.pow_succ', Nat.mul_assoc 3, Nat.mul_left_comm (2^j)]
    exact ⟨_,rfl⟩
  obtain ⟨a,da⟩ := db
  rcases f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨l,_,s⟩
  · omega
  · omega
  · have := Nat.mul_le_mul_right (b-1) l
    rw [Nat.mul_sub q,Nat.mul_one] at this
    omega

theorem largo {k t i d v r : Nat} (hk : k≤t) (ht : 3^(r+4) ∣ t)
    (e : 9*t+7+1=2^i*v) (h : iterar (d+i) (81*k+64)=iterar i (9*t+7))
    (p : peso (d+i) (81*k+64)≤i+r+2) : False := by
  let a := 81*k+64
  change iterar (d+i) a=_ at h
  change peso (d+i) a≤_ at p
  rw [sumar] at h
  rw [EntradaDirecta.sumarPeso] at p
  have z : iterar i (iterar d a)+1=3^i*v := by rw [h,Triangulo.racha _ _ _ e]
  obtain ⟨l,m,c,f,g⟩ := formaPeso z
  rw [← e] at g
  let q := 3^l
  change Forma q m at f
  have dv : 3^(peso d a+4) ∣ q*(9*t) := by
    apply Nat.dvd_trans (Nat.pow_dvd_pow 3 (show peso d a+4≤l+(2+(r+4)) by omega))
    rw [Nat.pow_add, Nat.pow_add 3 2]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ ht)
  obtain ⟨x,dx⟩ := dv
  rw [Nat.pow_add,Nat.mul_assoc] at dx
  let n := 81*x
  change q*(9*t)=3^(peso d a)*n at dx
  change iterar d a+m=q*(9*t+7+1) at g
  rw [show 9*t+7+1=8+9*t by omega,Nat.mul_add,dx,Nat.mul_comm q 8] at g
  have hc : 0<8*q-m := by unfold Forma at f; omega
  obtain ⟨b,_,ha,hb,hw⟩ := sombra hc (j:=d) (A:=a) (n:=n) (by omega)
  have rem : 81*k+64=b+81*(2^d*x) := by
    unfold n at ha
    rw [Nat.mul_left_comm (2^d)] at ha
    exact ha
  have big : 145≤b := by
    by_cases b64 : b=64
    · rw [b64] at hb
      exact False.elim (sesenta d q m f (by omega))
    omega
  have bound := EntradaDirecta.techo d b
  rw [hw,hb] at bound
  have cost := Nat.mul_le_mul_right n (Nat.le_trans
    (Nat.mul_le_mul_left (3^(peso d a)) (show 72≤b+1 by omega))
    (Nat.le_trans bound (Nat.mul_le_mul_left (2^d)
      (show 8*q-m+1≤8*q by unfold Forma at f; omega))))
  rw [Nat.mul_comm _ 72,Nat.mul_assoc 72,← dx] at cost
  have key : q*(72*(9*t))≤q*(8*(2^d*n)) := by
    rw [Nat.mul_left_comm q 72]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using cost
  have := Nat.le_of_mul_le_mul_left key (show 0<q by omega)
  unfold a at ha
  omega

theorem excluye {k t i j r : Nat} (hk : k≤t) (ht : 3^(r+4) ∣ t)
    (e : 2^i ∣ 9*t+7+1) (p : peso j (81*k+64)≤i+r+2) :
    iterar j (81*k+64) ≠ iterar i (9*t+7) := by
  intro h
  obtain ⟨v,hv⟩ := e
  by_cases hj : j<i
  · rw [show i=j+(i-j-1+1) by omega] at hv h
    exact corto hk hv h
  · rw [show j=j-i+i by omega] at h p
    exact largo hk ht hv h p

#print axioms excluye
end AnterioresSiete

namespace AnterioresSiete
theorem margenes : 3^631>2^1000 ∧ 3^200<2^317 ∧ 23^25<2^114 ∧
    1000^10000>2^9498 * 631^6310 * 369^3690 := by decide +kernel
#print axioms margenes
end AnterioresSiete

namespace AnterioresSiete

/- Masa multiplicada por 1000^n de tocar cero, con n bits pendientes.
   La decisión de si hay discordancia se toma antes del siguiente bit.
   Los dos subárboles pueden ser distintos incluso en una concordancia. -/
inductive Perdida : Nat → Nat → Nat → Prop where
  | cero (n) : Perdida n 0 (1000^n)
  | fin (j) : Perdida 0 (j+1) 0
  | iguales {n j a b} : Perdida n (j+1) a → Perdida n (j+1) b →
      Perdida (n+1) (j+1) (631*a+369*b)
  | distintos {n j a b} : Perdida n (j+2) a → Perdida n j b →
      Perdida (n+1) (j+1) (631*a+369*b)

theorem riesgo {n j m : Nat} (h : Perdida n j m) :
    631^j*m ≤ 369^j*1000^n := by
  induction h with
  | cero n => simp
  | fin j => simp
  | @iguales n j a b _ _ p q =>
    rw [Nat.mul_add,Nat.mul_left_comm _ 631, Nat.mul_left_comm _ 369,
        Nat.pow_succ' (m:=1000), Nat.mul_left_comm _ 1000]
    omega
  | @distintos n j a b _ _ p q =>
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.pow_succ,
        Nat.pow_succ' (m:=631) (n:=j),Nat.mul_assoc 631,Nat.mul_left_comm (631^j)]
    rw [Nat.pow_succ' (m:=369),Nat.pow_succ' (m:=1000),Nat.mul_assoc 369,
        Nat.mul_left_comm (369^j)]
    rw [Nat.pow_succ' (m:=369),Nat.pow_succ' (m:=369),Nat.mul_assoc 369,
        Nat.mul_assoc 369] at p
    change 631^(j+1).succ*a ≤ _ at p
    omega

theorem masa {n m : Nat} (h : Perdida n 1 m) :
    262*1000^n ≤ 631*(1000^n-m) := by
  have := riesgo h
  simp only [Nat.pow_one] at this
  omega

#print axioms masa
end AnterioresSiete
