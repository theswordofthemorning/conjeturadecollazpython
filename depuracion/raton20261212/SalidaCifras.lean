/- Prescribir cualquier prolongación de los bits ya fijados de z, con t fijo. -/
import SalidaTestigos
namespace SalidaIndice
open FijoP

theorem orden {i k b : Nat} (ho : b%2=1)
    (he : 9^i*b%2^(k+3)=b%2^(k+3)) : 2^k ∣ i := by
  have hp : 1≤9^i := Nat.pow_pos (by decide)
  have hh : ((9^i-1)*b+b)%2^(k+3)=(0+b)%2^(k+3) := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp,Nat.zero_add,he]
  have hv := Dirigir.cancelar_suma hh
  rw [Nat.zero_mod,Nat.mul_comm] at hv
  obtain ⟨n,hn⟩ := Transporte.cancelar_impar _ _ _ ho (Nat.dvd_of_mod_eq_zero hv)
  have h1 : 1<2^(k+3) := Nat.one_lt_pow (by omega) (by decide)
  apply Retiro.orden
  rw [show 9^i=1+2^(k+3)*n by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1]

theorem prolongacion {r k h t w : Nat} (ht : t%2=1) (hk : 3≤k) (hr : k+h≤815+2*r+2)
    (hw : w<2^(k+h)) (he : z r t%2^k=w%2^k) :
    ∃ v, v<2^h ∧ ∀ j, z (r+2^(k-2)*(v+2^h*j)) t%2^(k+h)=w := by
  have h8 : 8 ∣ 2^k := Nat.pow_dvd_pow 2 hk
  have hb : z r t%8=w%8 := by
    rw [←Nat.mod_mod_of_dvd _ h8,he,Nat.mod_mod_of_dvd _ h8]
  obtain ⟨i,hi,hz⟩ := clase (k:=k-3+h) (r:=r) (by omega) ht
    (by rw [show k-3+h+3=k+h by omega]; exact hw) hb
  rw [show k-3+h+3=k+h by omega] at hz
  have h0 := hz 0
  rw [Nat.mul_zero,Nat.add_zero,trasladar_z hr] at h0
  have hd : 2^k ∣ 2^(k+h) := Nat.pow_dvd_pow 2 (by omega)
  have hv : 9^i*z r t%2^k=z r t%2^k := by
    rw [←Nat.mod_mod_of_dvd _ hd,h0,he]
  obtain ⟨v,hv⟩ := orden (i:=i) (k:=k-3) (impar r ht) (by rw [Nat.sub_add_cancel hk]; exact hv)
  refine ⟨v,?_,?_⟩
  · rw [hv,Nat.pow_add] at hi
    exact Nat.lt_of_mul_lt_mul_left hi
  intro j
  have hj := hz j
  rw [hv,Nat.pow_add, Nat.mul_assoc (2^(k-3)),←Nat.mul_add,
    ←Nat.mul_assoc 2,←Nat.pow_succ',Nat.succ_eq_add_one,show k-3+1=k-2 by omega] at hj
  exact hj

#print axioms prolongacion


theorem elevar {r k h t c p : Nat} (ht : t%2=1) (hk : 3≤k) (hr : k+h≤815+2*r+2)
    (_hc : 0<c) (hl : c<2^k) (hz : z r t%2^k=2^k-c) (hp : p<2^h) (ho : p%2=1) :
    ∃ v, v<2^h ∧ ∀ j, ∃ u, z (r+2^(k-2)*(v+2^h*j)) t+c=2^k*(p+2^h*u) := by
  have hp' : c≤2^k*p := Nat.le_trans (Nat.le_of_lt hl)
    (Nat.le_mul_of_pos_right _ (by omega))
  have hw : 2^k*p-c<2^(k+h) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mul_lt_mul_of_pos_left hp (Nat.two_pow_pos _))
  have he : z r t%2^k=(2^k*p-c)%2^k := by
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (by omega : 1≤p)
    rw [hz,hx,Nat.mul_add,Nat.mul_one,show 2^k+2^k*x-c=2^k-c+2^k*x by omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨v,hv,her⟩ := prolongacion ht hk hr hw he
  refine ⟨v,hv,fun j => ?_⟩
  let a := z (r+2^(k-2)*(v+2^h*j)) t
  have hh := Nat.mod_add_div a (2^(k+h))
  rw [show a%2^(k+h)=2^k*p-c from her j,Nat.pow_add] at hh
  refine ⟨a/2^(k+h),?_⟩
  change a+c=_
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.pow_add]
  omega

#print axioms elevar
end SalidaIndice
