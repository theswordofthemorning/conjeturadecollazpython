/- Comparar cualquier exponente menor, sin fijar la diferencia. -/
import CatorceMersenne

namespace PruebaM
open Salidas TresUnos Copa

theorem envolvente {i l : Nat} (hi : i≤l) (x : Nat) :
    x+1≤2^l*(iterar i x+1) ∧ 2^l*(iterar i x+1)≤3^l*(x+1) := by
  induction l generalizing i x with
  | zero =>
    rw [show i=0 by omega]
    simp [iterar]
  | succ l ih =>
    have aux (a y : Nat) (h1 : x+1≤2*(y+1)) (h2 : 2*(y+1)≤3*(x+1))
        (h3 : y+1≤2^l*(a+1) ∧ 2^l*(a+1)≤3^l*(y+1)) :
        x+1≤2^(l+1)*(a+1) ∧ 2^(l+1)*(a+1)≤3^(l+1)*(x+1) := by
      have h := Nat.mul_le_mul_left (3^l) h2
      rw [Nat.mul_left_comm (3^l) 2,←Nat.mul_assoc (3^l) 3,←Nat.pow_succ] at h
      change 2*(3^l*(y+1))≤3^(l+1)*(x+1) at h
      rw [Nat.pow_succ',Nat.mul_assoc]
      omega
    cases i with
    | zero => exact aux _ x (by omega) (by omega) (ih (Nat.zero_le _) x)
    | succ i =>
      apply aux _ (T x) _ _ (ih (show i≤l by omega) (T x)) <;> unfold T <;> split <;> omega

theorem distancia {b c l : Nat} (he : Corto b c l) : b≤c+l := by
  obtain ⟨i,j,hi,hj,hh⟩ := he
  have hl := (envolvente hi (Z b)).1
  have hr := (envolvente hj (Z c)).2
  rw [hh,suma_uno] at hl
  rw [suma_uno,←Nat.pow_add,Nat.add_comm l c] at hr
  exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_trans hl hr)

theorem simultaneo {b c l : Nat} (hb : 2*l≤b) :
    Corto b c l ↔ iterar l (Z b)=iterar l (Z c) := by
  constructor
  · intro h
    have := distancia h
    exact (reloj (by omega) (by omega)).mp h
  exact fun he => ⟨l,l,Nat.le_refl _,Nat.le_refl _,he⟩

theorem peso_le (k a : Nat) : peso k a≤k := by
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [peso]
    have := ih (T a)
    omega

theorem cabeza {k a : Nat} (ha : a<2^k) : iterar k a < 3^k := by
  have h := (envolvente (Nat.le_refl k) a).2
  have h' := Nat.mul_le_mul_left (3^k) ha
  rw [Nat.mul_comm (3^k) (2^k)] at h'
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h h') (Nat.pow_pos (by decide))

#print axioms distancia
#print axioms simultaneo
#print axioms cabeza

theorem cociente {c k a t : Nat} (hk : 0<k) (hc : 2*k≤c)
    (ha : a<2^k) (ht : Z c=a+2^k*t) : 3^k≤t := by
  have he := suma_uno c
  have hl := Nat.pow_le_pow_right (by decide : 0<3) hc
  rw [Nat.two_mul,Nat.pow_add] at hl
  have hp := Nat.pow_lt_pow_left (by decide : 2<3) (Nat.ne_of_gt hk)
  have hh := Nat.mul_lt_mul_of_pos_right hp (Nat.pow_pos (by decide : 0<3) (n:=k))
  by_cases h : 3^k≤t
  · exact h
  have hu := Nat.mul_le_mul_left (2^k) (show t+1≤3^k by omega)
  rw [Nat.mul_add,Nat.mul_one] at hu
  omega

theorem corte {b k c z : Nat} (hb : 3*k<b) (hd : c+1<b)
    (hz : Z b=2^k*z) (ho : z%2=1) (hk : 0<k) (he : Corto b c (k+1)) :
    iterar k (Z c)=3*z+1 := by
  have hp := distancia he
  have hg := (reloj (by omega) (by omega)).mp he
  have hn := barrera (k:=k) hb ⟨z,hz⟩ hd (Nat.le_refl k) (Nat.le_refl k)
  rw [hz,dobles] at hn
  rw [sumar,sumar k 1 (Z c),hz,dobles] at hg
  change T z=T (iterar k (Z c)) at hg
  unfold T at hg
  rw [if_neg (by omega : ¬z%2=0)] at hg
  split at hg <;> omega

#print axioms cociente
#print axioms corte

theorem invertir {c k a t z d : Nat} (ha : a<2^k) (ht : Z c=a+2^k*t)
    (hz : Z (c+d)=2^k*z) :
    ∃ r, 3^d*(a+1)=2^k*r+1 ∧ z=r+3^d*t ∧ r<3^d := by
  have hv := suma_uno (c+d)
  rw [hz,Nat.add_comm c d,Nat.pow_add,←suma_uno c,ht,
      Nat.add_right_comm a,Nat.mul_add,Nat.mul_left_comm (3^d) (2^k)] at hv
  have hh : 0<3^d*(a+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hp : 3^d*t≤z := Nat.le_of_mul_le_mul_left (by omega : 2^k*(3^d*t)≤2^k*z)
    (Nat.pow_pos (by decide))
  refine ⟨z-3^d*t,?_,by omega,?_⟩
  · rw [Nat.mul_sub]
    omega
  have hl := Nat.mul_le_mul_left (3^d) (show a+1≤2^k from ha)
  rw [Nat.mul_comm (3^d) (2^k)] at hl
  apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
  rw [Nat.mul_sub]
  omega

theorem necesaria {k c d z : Nat} (hk : 0<k) (hb : 3*k<c+d) (hd : 2≤d)
    (hz : Z (c+d)=2^k*z) (ho : z%2=1) (he : Corto (c+d) c (k+1)) : Exacta k d := by
  have hh := corte hb (by omega) hz ho hk he
  let a := Z c%2^k
  let t := Z c/2^k
  have ha : a<2^k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have ht : Z c=a+2^k*t := (Nat.mod_add_div _ _).symm
  have hl := distancia he
  have hm := cociente hk (by omega) ha ht
  obtain ⟨r,hr,hu,hr'⟩ := invertir ha ht hz
  rw [ht,trasladar,hu,Nat.mul_add,←Nat.mul_assoc 3 (3^d),show 3*3^d=3^(d+1) from Nat.pow_succ'.symm] at hh
  have hf := Nat.lt_of_lt_of_le (cabeza ha) hm
  have hs : 3^(d+1)≤3^(peso k a) := by
    by_cases H : 3^(d+1)≤3^(peso k a)
    · exact H
    have hg := Nat.mul_le_mul_right t (show 3^(peso k a)+1≤3^(d+1) by omega)
    rw [Nat.add_mul,Nat.one_mul] at hg
    omega
  have hp := Nat.le_trans hs (Nat.pow_le_pow_right (by decide : 0<3) (peso_le k a))
  have hq : 3*r+1<t := by
    rw [Nat.pow_succ] at hp
    omega
  have hv := (iguales (u:=peso k a) (v:=d+1) hf hq).mp (by omega)
  exact ⟨a,r,ha,hr,hv.2,hv.1⟩

theorem caracterizacion {k c d z : Nat} (hk : 0<k) (hb : 3*k<c+d) (hd : 2≤d)
    (hz : Z (c+d)=2^k*z) (ho : z%2=1) :
    Corto (c+d) c (k+1) ↔ Exacta k d := by
  refine ⟨necesaria hk hb hd hz ho,?_⟩
  rintro ⟨a,r,hf⟩
  have hp := hf.2.2.1
  have hl := peso_le k a
  have he := optimo hf (by omega) hz ho
  rw [Nat.add_sub_cancel] at he
  exact ⟨k+1,k+1,Nat.le_refl _,Nat.le_refl _,he⟩

#print axioms necesaria
#print axioms caracterizacion

theorem uno (s : Nat) : iterar s 1=s%2+1 ∧ peso s 1=(s+1)/2 := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    match s with
    | 0 => decide
    | 1 => decide
    | n+2 =>
      have h := ih n (by omega)
      rw [iterar,iterar,peso,peso,show T 1=2 by decide,show T 2=1 by decide]
      omega

theorem copia {k d b z : Nat} (hf : Exacta k d) (ht : k+d+1≤b)
    (s : Nat) (hz : Z b=2^(k+s)*z) :
    iterar (k+s) (Z (b-d)) = 3^((s+1)/2+1)*z + (s%2+1) := by
  obtain ⟨a,r,ha⟩ := hf
  rw [Nat.pow_add,Nat.mul_assoc] at hz
  obtain ⟨hi,hp⟩ := uno s
  rw [sumar,adelanto ha ht hz,Nat.mul_left_comm 3 (2^s),Nat.add_comm _ 1,
    trasladar,hi,hp,Nat.pow_succ, Nat.mul_assoc (3^_), Nat.add_comm]

theorem unica_aux {k l d : Nat} (ha : Exacta k d) (hb : Exacta l d) (hl : k<l) : False := by
  let b := 2^l*(l+d+1)
  have hs : l+d+1≤b := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  obtain ⟨t,he⟩ := potencia l (l+d+1)
  have hz : Z b=2^l*(2*t) := by unfold Z b; rw [he,Nat.add_sub_cancel,Nat.pow_succ,Nat.mul_assoc]
  have ht : 0<2*t := by
    have hm := Nat.pow_lt_pow_right (by decide : 1<3) (show 0<b by omega)
    rw [←suma_uno b,hz] at hm
    by_cases h : 2*t=0
    · rw [h,Nat.mul_zero] at hm
      omega
    omega
  obtain ⟨a,r,hf⟩ := hb
  have hh := adelanto hf hs hz
  have hg := copia (b:=b) (z:=2*t) ha (by omega) (l-k)
    (by rw [Nat.add_sub_of_le (by omega : k≤l),hz])
  rw [Nat.add_sub_of_le (by omega : k≤l),hh] at hg
  have h9 : 9≤3^((l-k+1)/2+1) :=
    Nat.pow_le_pow_right (by decide : 0<3) (show 2≤(l-k+1)/2+1 by omega)
  have := Nat.mul_le_mul_right (2*t) h9
  omega

theorem unica {k l d : Nat} (ha : Exacta k d) (hb : Exacta l d) : k=l := by
  rcases Nat.lt_trichotomy k l with h|h|h
  · exact False.elim (unica_aux ha hb h)
  · exact h
  exact False.elim (unica_aux hb ha h)

#print axioms copia
#print axioms unica

theorem comprimido (h x : Nat) :
    2^h*(iterar h x+1)=3^h*(x+1) ∨
    3*(2^h*(iterar h x+1))≤2*(3^h*(x+1)) := by
  induction h generalizing x with
  | zero => left; simp [iterar]
  | succ h ih =>
    have hh : 2*(T x+1)=3*(x+1) ∨ 2*(T x+1)≤2*(x+1) := by
      unfold T
      split <;> omega
    rw [iterar,Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc]
    rcases hh with he|he
    · have ha := congrArg (3^h * ·) he
      rw [Nat.mul_left_comm (3^h) 2,Nat.mul_left_comm (3^h) 3] at ha
      rcases ih (T x) with ht|ht
      · left; omega
      right; omega
    have ha := Nat.mul_le_mul_left (3^h) he
    rw [Nat.mul_left_comm (3^h) 2,Nat.mul_left_comm (3^h) 2 (x+1)] at ha
    have := (envolvente (Nat.le_refl h) (T x)).2
    right
    omega

theorem expandido (h x : Nat) :
    2^h*iterar h x=x ∨ 3*x≤2^h*iterar h x := by
  induction h generalizing x with
  | zero => left; simp [iterar]
  | succ h ih =>
    have hh : 2*T x=x ∨ 3*x≤2*T x := by unfold T; split <;> omega
    rw [iterar,Nat.pow_succ',Nat.mul_assoc]
    rcases ih (T x) with ht|ht <;> rcases hh with he|he <;> omega

theorem diferencia (h : Nat) (hh : 2≤h) : 2^h+2<3^h := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases hl : h=1
    · subst h; decide
    have := ih (by omega)
    rw [Nat.pow_succ,Nat.pow_succ]
    omega

theorem separado {h z u : Nat} (hh : 2≤h) (hz : 2≤z) (hu : u≤2) :
    iterar h z ≠ iterar h (3^h*z+u) := by
  intro he
  have ha := comprimido h z
  have hb := expandido h (3^h*z+u)
  have hc := diferencia h hh
  have pos : 0<2^h := Nat.pow_pos (by decide)
  have hd := Nat.mul_le_mul_left (3^h) hz
  rw [←he] at hb
  rw [Nat.mul_add (2^h),Nat.mul_one,Nat.mul_add (3^h),Nat.mul_one] at ha
  rcases ha with h1|h1 <;> rcases hb with h2|h2 <;> omega

#print axioms separado

theorem demora {k d s b z : Nat} (hf : Exacta k d) (hs : 0<s)
    (hb : 3*(k+s)+3≤b) (hz : Z b=2^(k+s)*z) :
    ¬Corto b (b-d) (k+s+((s+1)/2+1)) := by
  intro he
  have hd : d+1≤k := by
    obtain ⟨a,r,hh⟩ := hf
    rw [←hh.2.2.1]
    exact peso_le _ _
  have ht : 2≤z := by
    have hl := cociente (k:=k+s) (a:=0) (t:=z) (c:=b) (by omega)
      (by omega) (Nat.pow_pos (by decide)) (by rw [Nat.zero_add,hz])
    have hh : 3≤3^(k+s) := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤k+s by omega)
    omega
  have hh := (simultaneo (by omega)).mp he
  have hc := copia hf (by omega) s hz
  rw [sumar,sumar (k+s) _ (Z (b-d)),hc,hz,dobles] at hh
  exact separado (by omega) ht (by omega) hh

theorem demora_cuatro {s b : Nat} (hs : 0<s) (hb : 3*(13+s)+3≤b)
    (hz : 2^(13+s) ∣ Z b) :
    ¬Corto b (b-4) (13+s+((s+1)/2+1)) := by
  obtain ⟨z,hz⟩ := hz
  exact demora (diecisiete (13,4) (by decide)) hs hb hz

#print axioms demora
#print axioms demora_cuatro
end PruebaM
