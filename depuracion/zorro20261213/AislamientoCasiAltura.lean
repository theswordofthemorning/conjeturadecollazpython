/- Evitar una ventana larga cuesta perder la terminación 1101.
   El entero m de la corrección describe (T^i x+1) en la escala inicial. -/
namespace AislamientoCasiAltura

theorem altura (p N A v w : Nat) (c : A<81*N) (t : v≤N)
    (r : 7*N≤8*p) (f : v*(54*p+13)≤w*(A+v)) (g : 0<v) :
    v<2*w := by
  have a : A+v<2*(54*p+13) := by omega
  apply Classical.byContradiction
  intro h
  have b := Nat.mul_le_mul_right (54*p+13) (show 2*w≤v by omega)
  have z := Nat.mul_lt_mul_of_pos_left a (show 0<w by
    by_cases j : w=0
    · rw [j,Nat.zero_mul] at f
      have e := Nat.mul_le_mul_left v (show 1≤54*p+13 by omega)
      rw [Nat.mul_one] at e
      omega
    omega)
  rw [Nat.mul_comm 2 w,Nat.mul_assoc] at b
  omega

theorem tarde (H J L i : Nat) (p : H+L<J)
    (e : 4*i+4≤L) (f : J≤H+4*i+2) : False := by omega

theorem pesos : 2^3<3^2 ∧ 3^5<2^8 ∧ 15<16 ∧ 3^2<2^5 := by decide

theorem correccion (k m n : Nat) (t : m<k) (v : n<k)
    (e : k ∣ (m+k)-n) : m=n := by
  obtain ⟨a,b⟩ := e
  by_cases r : a=0
  · rw [r,Nat.mul_zero] at b
    omega
  by_cases s : a=1
  · rw [s,Nat.mul_one] at b
    omega
  have h := Nat.mul_le_mul_left k (show 2≤a by omega)
  omega

#print axioms altura
#print axioms tarde
#print axioms pesos
#print axioms correccion
end AislamientoCasiAltura
