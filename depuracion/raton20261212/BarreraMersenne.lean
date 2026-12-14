/- Los prefijos pares de 3^B−1 impiden bajar a otro par de exponentes
   con dos relojes acotados, incluso eligiendo libremente el par menor. -/
import PruebaMersenne
namespace PruebaM
open Salidas Copa

theorem suma_uno (b : Nat) : Z b+1=3^b := Nat.sub_add_cancel (Nat.pow_pos (by decide))

theorem afine (c j : Nat) :
    ∃ q e, 2^j*iterar j (Z c)+1=3^q+e ∧ e+2^j≤3^j ∧
      q≤c+j ∧ (e=0 → q≤c+1) ∧ c≤q := by
  induction j with
  | zero =>
    refine ⟨c,0,?_,by decide,by omega,by omega,by omega⟩
    simpa [iterar] using suma_uno c
  | succ j ih =>
    obtain ⟨q,e,ha,hb,hq,he,hc⟩ := ih
    rw [sumar j 1,Nat.pow_succ,Nat.mul_assoc]
    change ∃ q e, 2^j*(2*T (iterar j (Z c)))+1=3^q+e ∧ _
    by_cases h : iterar j (Z c)%2=0
    · have hh : 2*T (iterar j (Z c))=iterar j (Z c) := by unfold T; rw [if_pos h]; omega
      refine ⟨q,e,by rw [hh,ha],?_,by omega,he,hc⟩
      rw [Nat.pow_succ]
      omega
    have hj : j≠0 := by
      intro hz
      rw [hz,iterar] at h
      have hp : 3^c%2=1 := by rw [Nat.pow_mod]; simp
      have := suma_uno c
      omega
    have ht : 2≤2^j := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤j by omega)
    have hh : 2*T (iterar j (Z c))=3*iterar j (Z c)+1 := by unfold T; rw [if_neg h]; omega
    refine ⟨q+1,3*e+2^j-2,?_,?_,by omega,?_,by omega⟩
    · rw [hh,Nat.mul_add,Nat.mul_left_comm (2^j) 3,Nat.pow_succ]
      omega
    · rw [Nat.pow_succ]
      omega
    intro h0
    by_cases hs : j=1
    · have hz : iterar 1 (Z c)*2=Z c := by
        have hp : 3^c%2=1 := by rw [Nat.pow_mod]; simp
        have := suma_uno c
        change T (Z c)*2=Z c
        unfold T
        split <;> omega
      rw [hs] at ha
      have := suma_uno c
      have hq' : 3^q=3^c := by omega
      by_cases hs' : q≤c
      · omega
      have := Nat.pow_lt_pow_right (by decide : 1<3) (show c<q by omega)
      omega
    have hh' : 4≤2^j := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤j by omega)
    omega

#print axioms afine

theorem cuenta {b c i j k q e : Nat} (hb : 3*k<b) (hi : i≤k) (hj : j≤k)
    (he : e+2^j≤3^j) (hc : e=0 → q≤c+1)
    (h : 2^j*3^b+2^i=2^i*3^q+(2^i*e+2^j)) : b≤c+1 := by
  have h2 : 0<2^i := Nat.pow_pos (by decide)
  have h3 : 0<2^j := Nat.pow_pos (by decide)
  have h4 : 2^i≤3^k := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) i)
    (Nat.pow_le_pow_right (by decide) hi)
  have h5 : 3^j≤3^k := Nat.pow_le_pow_right (by decide) hj
  have hl : 2^i*e+2^j≤3^(2*k) := by
    rw [Nat.two_mul,Nat.pow_add]
    have hm := Nat.mul_le_mul h4 (Nat.le_trans he h5)
    rw [Nat.mul_add] at hm
    have hh := Nat.le_mul_of_pos_left (2^j) h2
    omega
  have hq : 2*k<q := by
    by_cases H : 2*k<q
    · exact H
    have hp : 2^i*3^q≤3^(3*k) := by
      rw [show 3*k=k+2*k by omega,Nat.pow_add]
      exact Nat.mul_le_mul h4 (Nat.pow_le_pow_right (by decide) (by omega))
    have ha : 3^(3*k+1)≤3^b := Nat.pow_le_pow_right (by decide) hb
    rw [Nat.pow_succ] at ha
    have hs : 3^(2*k)≤3^(3*k) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.le_mul_of_pos_left (3^b) h3
    omega
  have hm : 2^i=2^i*e+2^j := by
    have ha := congrArg (· % 3^(2*k+1)) h
    have hh : 3^(2*k+1) ∣ 2^j*3^b := Nat.dvd_mul_left_of_dvd
      (Nat.pow_dvd_pow 3 (by omega)) _
    have hg : 3^(2*k+1) ∣ 2^i*3^q := Nat.dvd_mul_left_of_dvd
      (Nat.pow_dvd_pow 3 hq) _
    have h6 : 2^i<3^(2*k+1) := Nat.lt_of_le_of_lt h4
      (Nat.pow_lt_pow_right (by decide) (by omega))
    have h7 := Nat.lt_of_le_of_lt hl
      (Nat.pow_lt_pow_right (by decide : 1<3) (show 2*k<2*k+1 by omega))
    have aux (m u v : Nat) (hv : m ∣ u) (hs : v<m) : (u+v)%m=v := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hv,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hs]
    rwa [aux _ _ _ hh h6,aux _ _ _ hg h7] at ha
  have hz : e=0 := by
    by_cases he' : e=0
    · exact he'
    have := Nat.le_mul_of_pos_right (2^i) (show 0<e by omega)
    omega
  rw [hz,Nat.mul_zero, Nat.zero_add] at hm
  rw [hz,Nat.mul_zero,Nat.zero_add,hm] at h
  have hq' := Nat.eq_of_mul_eq_mul_left h3 (Nat.add_right_cancel h)
  exact Nat.le_trans ((Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq hq')) (hc hz)

#print axioms cuenta

theorem barrera {b c i j k : Nat} (hb : 3*k<b) (hd : 2^k ∣ Z b)
    (hc : c+1<b) (hi : i≤k) (hj : j≤k) : iterar i (Z b)≠iterar j (Z c) := by
  intro he
  obtain ⟨q,e,ha,hl,_,hq,_⟩ := afine c j
  obtain ⟨v,hv⟩ := Nat.dvd_trans (Nat.pow_dvd_pow _ hi) hd
  have hh := suma_uno b
  rw [hv,dobles] at he
  rw [hv,he] at hh
  apply Nat.not_le_of_gt hc
  apply cuenta hb hi hj hl hq
  have hu := congrArg (2^i * ·) ha
  have ht := congrArg (2^j * ·) hh
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at hu
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at ht
  omega

theorem potencia (k m : Nat) : ∃ t, 3^(2^k*m)=2^(k+1)*t+1 := by
  induction k with
  | zero =>
    have he : 3^m%2=1 := by rw [Nat.pow_mod]; simp
    exact ⟨3^m/2, by rw [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    have he : 3^(2^k*m)%2=1 := by rw [Nat.pow_mod]; simp
    let u := (3^(2^k*m)+1)/2
    have hu : 3^(2^k*m)+1=2*u := by unfold u; omega
    refine ⟨t*u,?_⟩
    rw [show 2^(k+1)*m=2^k*m+2^k*m by rw [Nat.pow_succ',Nat.mul_assoc,Nat.two_mul],
      Nat.pow_add,Nat.pow_succ' (n:=k+1)]
    have hv := congrArg (2^(k+1)*t * ·) hu
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2,Nat.mul_assoc (2^(k+1)) t u] at hv
    have hg := congrArg (· * 3^(2^k*m)) ht
    rw [Nat.add_mul,Nat.one_mul] at hg
    rw [Nat.mul_assoc 2]
    omega

theorem infinitos (k m : Nat) (hm : 3*k<m) {c i j : Nat}
    (hc : c+1<2^k*m) (hi : i≤k) (hj : j≤k) :
    iterar i (Z (2^k*m))≠iterar j (Z c) := by
  have ht := Nat.le_mul_of_pos_left m (Nat.pow_pos (by decide : 0<2) (n:=k))
  apply barrera (Nat.lt_of_lt_of_le hm ht) _ hc hi hj
  obtain ⟨t,he⟩ := potencia k m
  refine ⟨2*t,?_⟩
  unfold Z
  rw [he,Nat.add_sub_cancel,Nat.pow_succ,Nat.mul_assoc]

#print axioms barrera
#print axioms infinitos
end PruebaM
