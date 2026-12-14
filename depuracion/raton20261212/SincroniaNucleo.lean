/- Antes de la cima, un encuentro desfasado tampoco evita la barrera. -/
import FuegoNucleo
import CatorceCimas

namespace PodaM
open Salidas PruebaM NucleoPositivo

theorem arriba (a : Nat) (ha : 38≤a) : iterar a (729*M a)=Z (a-14) := by
  have hx : M a+1=2^a*1 := by
    rw [Nat.mul_one]
    exact Nat.sub_add_cancel (Nat.pow_pos (by decide))
  apply Nat.add_right_cancel (m:=1)
  rw [escalado hx (Nat.le_refl a) ha,suma_uno,Nat.sub_self,Nat.pow_zero,Nat.one_mul,Nat.mul_one]

theorem sin_tres {b h : Nat} (hp : 0<h) (hh : h≤b) :
    ¬3^h ∣ iterar h (Z b)+1 := by
  obtain ⟨q,e,he,hl,_,_,hq⟩ := afine b h
  intro hd
  have hd1 := Nat.dvd_mul_left_of_dvd hd (2^h)
  rw [Nat.mul_add,Nat.mul_one] at hd1
  have hq' : 3^h ∣ 3^q := Nat.pow_dvd_pow _ (by omega)
  have hl' : 2^1≤2^h := Nat.pow_le_pow_right (by decide) hp
  have h2 : 2^h*iterar h (Z b)+2^h=3^q+(e+2^h-1) := by omega
  rw [h2] at hd1
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((Nat.dvd_add_right hq').mp hd1)

theorem techo (b h : Nat) :
    3^b ≤ 2^h*(iterar h (Z b)+1) :=
  (suma_uno b) ▸ (envolvente (Nat.le_refl h) (Z b)).1

theorem temprano {a b i h : Nat} (hl : i≤a) (hp : 0<h) (hh : h≤b)
    (hc : 3^h*2^a<3^b) :
    iterar i (M a) ≠ iterar h (Z b) := by
  intro he
  by_cases hi : i<h
  · have hu := (envolvente (Nat.le_of_lt hi) (M a)).2
    have hm : M a+1=2^a := Nat.sub_add_cancel (Nat.pow_pos (by decide))
    rw [he,hm] at hu
    exact Nat.not_le_of_gt hc (Nat.le_trans (techo b h) hu)
  apply sin_tres hp hh
  rw [←he]
  have hx : M a+1=2^a*1 := by
    rw [Nat.mul_one]
    exact Nat.sub_add_cancel (Nat.pow_pos (by decide))
  rw [original hx hl]
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _

theorem previa {h : Nat} (hl : 33≤h) :
    2^h*(3^38*729) ≤ 2^38*3^(h+14) := by
  induction hl with
  | refl => decide
  | @step h hl ih =>
    rw [Nat.pow_succ',show h+1+14=h+14+1 by omega,Nat.pow_succ' (n:=h+14),
        Nat.mul_assoc,Nat.mul_left_comm (2^38)]
    omega


theorem temprano_multiplo {a i h : Nat} (hi : i≤a) (hp : 33≤h) (hh : h≤a)
    (hc : 3^(h+14)*2^a<3^a) :
    iterar i (729*M a) ≠ iterar h (Z a) := by
  by_cases ht : 38≤i
  · have hv := congrArg (iterar (i-38)) (desplazar (Nat.le_trans ht hi))
    rw [← sumar,← sumar,show 38+(i-38)=i by omega,show 24+(i-38)=i-14 by omega] at hv
    rw [hv]
    apply temprano (by omega) (by omega) hh
    refine Nat.lt_of_le_of_lt ?_ hc
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
  intro he
  have h1 := (envolvente (by omega : i≤38) (729*M a)).2
  rw [he] at h1
  have hm : M a+1=2^a := Nat.sub_add_cancel (Nat.pow_pos (by decide))
  have h2 := Nat.le_trans h1
    (Nat.mul_le_mul_left (3^38) (show 729*M a+1≤729*2^a by omega))
  have h3 := Nat.mul_le_mul_left (2^h) h2
  rw [Nat.mul_left_comm (2^h) (2^38),← Nat.mul_assoc (3^38),← Nat.mul_assoc (2^h)] at h3
  have h4 := Nat.le_trans h3 (Nat.mul_le_mul_right (2^a) (previa hp))
  rw [Nat.mul_assoc (2^38)] at h4
  have h5 := Nat.le_of_mul_le_mul_left h4 (by decide)
  exact Nat.not_le_of_gt hc (Nat.le_trans (techo a h) h5)

theorem cond_aux (t : Nat) :
    3^(33+t+14)*2^(128+3*t)<3^(128+3*t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 128+3*(t+1)=128+3*t+3 by omega,
        show 33+(t+1)+14=33+t+14+1 by omega,Nat.pow_succ',
        Nat.pow_add 2 (128+3*t),Nat.pow_add 3 (128+3*t)]
    rw [Nat.mul_assoc,← Nat.mul_assoc (3^(33+t+14))]
    omega

theorem condicion {a h : Nat} (hp : 33≤h) (hc : 128+3*(h-33)≤a) :
    3^(h+14)*2^a<3^a := by
  have hu := cond_aux (h-33)
  rw [show 33+(h-33)=h by omega] at hu
  induction hc with
  | refl => exact hu
  | @step n _ ih =>
    rw [Nat.pow_succ 2 n,Nat.pow_succ 3 n,← Nat.mul_assoc]
    omega


theorem final_izq {a h i : Nat} (hp : 33≤h) (hc : 128+3*(h-33)≤a) (hi : i≤a+h)
    (he : iterar i (M a)=iterar (a+h) (729*M a)) : i=a+h := by
  rw [sumar a h,arriba _ (by omega)] at he
  by_cases hl : i≤a
  · have hg := condicion hp hc
    rw [Nat.pow_add, Nat.mul_right_comm,
      show 3^a=3^(a-14)*3^14 by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]] at hg
    have hf := Nat.lt_of_mul_lt_mul_right hg
    exact False.elim (temprano hl (by omega) (by omega) hf he)
  have hg : a+(i-a)=i := by omega
  rw [← hg,sumar,cima] at he
  have := sincronia (by omega) (by omega) (by omega) (by omega) he
  omega

theorem final_der {a h j : Nat} (hp : 33≤h) (hc : 128+3*(h-33)≤a) (hj : j≤a+h)
    (he : iterar (a+h) (M a)=iterar j (729*M a)) : j=a+h := by
  rw [sumar a h,cima] at he
  by_cases hl : j≤a
  · exact False.elim (temprano_multiplo hl hp (by omega) (condicion hp hc) he.symm)
  have hg : a+(j-a)=j := by omega
  rw [← hg,sumar,arriba _ (by omega)] at he
  have := sincronia (by omega) (by omega) (by omega) (by omega) he
  omega

theorem sincronizar {a h i j : Nat} (hp : 33≤h) (hc : 128+3*(h-33)≤a)
    (hi : i≤a+h) (hj : j≤a+h) (he : iterar i (M a)=iterar j (729*M a)) : i=j := by
  by_cases hl : i≤j
  · have hh := congrArg (iterar (a+h-j)) he
    rw [← sumar,← sumar,Nat.add_sub_of_le hj] at hh
    have := final_izq hp hc (by omega) hh
    omega
  have hh := congrArg (iterar (a+h-i)) he
  rw [← sumar,← sumar,Nat.add_sub_of_le hi] at hh
  have := final_der hp hc (by omega) hh
  omega

#print axioms sincronizar
end PodaM
