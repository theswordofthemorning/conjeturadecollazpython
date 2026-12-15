/- Toda visita al tramo final se puede deshacer cuando la longitud
   de la racha supera la escala determinada por los pares previos. -/
import CosteRacha
import ListoAfin
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2500000
attribute [local irreducible] iterar peso T

theorem ultimoRacha {H L B p j m x y : Nat} (b : H+2≤p+B) (hp : 2≤p)
    (d : 3^(L+1) ∣ y+1) (e : 3*x+1=2*y)
    (z : 2^(L+1)*3^B<3^(L+1))
    (a : Alcanza (H+(L+1)) (p+(L+1)) y m j) :
    ∃ i, j=i+1 ∧ Alcanza (H+L) (p+L) x m i := by
  obtain ⟨v,w,c⟩ := a
  cases j with
  | zero =>
    simp only [peso,Nat.sub_zero,Nat.pow_zero,Nat.one_mul] at c
    have l := pasaCoste b (Nat.zero_le H) (L:=L+1) (by simpa using c)
    omega
  | succ j =>
    rw [(ultimo j m).1] at v
    rw [(ultimo j m).2] at w c
    rcases marcha (iterar j m) with ⟨f,g⟩|⟨f,g⟩
    · rw [f,Nat.add_zero] at w c
      have l := cuestaPar b hp d (by omega : iterar j m=2*y) w c
      omega
    · rw [f,←Nat.add_assoc p L 1,Nat.add_sub_add_right,Nat.pow_succ',
          Nat.mul_assoc,←Nat.add_assoc H L 1,Nat.pow_succ _ (H+L)] at c
      exact ⟨j,rfl,by omega,by omega,by omega⟩

theorem retrocesoRacha {H L K B p j m x : Nat} (b : H+2≤p+B) (hp : 2≤p)
    (d : 2^L ∣ x+1)
    (lim : ∀ t, K<t → 2^t*3^B<3^t)
    (a : Alcanza (H+L) (p+L) (iterar L x) m j) :
    ∃ i, j=i+(L-min L K) ∧
     Alcanza (H+min L K) (p+min L K) (iterar (min L K) x) m i := by
  induction L generalizing j with
  | zero => exact ⟨j,by simp,by simpa using a⟩
  | succ L ih =>
    by_cases u : L+1≤K
    · rw [Nat.min_eq_left u]
      exact ⟨j,by omega,a⟩
    have r := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show L≤L+1 by omega)) d
    have w := (racha _ _).mpr d L (by omega)
    have e : 3*iterar L x+1=2*iterar (L+1) x := by
      rw [(ultimo L x).1]
      unfold T
      split <;> omega
    obtain ⟨q,t⟩ := d
    have v := ultimoRacha b hp (show 3^(L+1) ∣ iterar (L+1) x+1 from ⟨q,unos t⟩)
      e (lim _ (by omega)) a
    obtain ⟨i,rfl,h⟩ := v
    obtain ⟨l,k,g⟩ := ih r h
    rw [show min (L+1) K=min L K by omega]
    exact ⟨l,by omega,g⟩

theorem tresPares (B t : Nat) (h : 3*B<t) : 2^t*3^B<3^t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3*B+1≤t by omega)
  have u : 2^(3*B)*3^B≤3^(3*B) := by
    rw [Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have v := Nat.mul_le_mul u (Nat.pow_le_pow_left (by decide : 2≤3) k)
  have d := Nat.mul_pos (Nat.pow_pos (n:=3*B) (by decide : 0<3))
    (Nat.pow_pos (n:=k) (by decide : 0<3))
  rw [Nat.pow_add 2 _ k,Nat.pow_add 3 _ k,Nat.pow_succ,Nat.pow_succ 3 (3*B),
      show 2^(3*B)*2*2^k*3^B=2*(2^(3*B)*3^B*2^k) by ac_rfl,
      show 3^(3*B)*3*3^k=3*(3^(3*B)*3^k) by ac_rfl]
  omega

#print axioms ultimoRacha
#print axioms retrocesoRacha
#print axioms tresPares
end RamaImpar
