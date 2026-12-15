/- Multiplicidades por palabra. Se separan el paso aritmético,
   la condición de ocupación y el certificado finito de continuaciones. -/
import FaseConstante
namespace Franjas.Continuaciones
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral Cuenta Estrecha Enlace
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1000000

theorem reserva {j N l i : Nat} (a : 0<j) (b : j≤N+1)
    (t : limite (N+2) l ≤ i) : 21+64 ≤ fecha j ∧ fecha j+l+116<i := by
  have q := (Interiores.reserva a b t).1
  have u := Estrecha.antes b
  unfold limite at t
  omega

-- En la altura baja se dispone de un factor tres adicional.
theorem distanciaBaja {r x y u : Nat} (t : r≤1024*2^(u+8))
    (a : Enlace.En r (3^14) x) (b : Enlace.En r (3^14) y) : 3*(x-y) < 81*2^u := by
  have v := Nat.two_pow_pos u
  rw [Nat.pow_add] at t
  unfold Enlace.En Enlace.escala at a b
  omega

theorem multiplicidad {l x y : Nat} (a : y ≤ x)
    (b : x%81 = y%81) (c : Coincide l x y) :
    ∃ k, x = y + 81*2^l*k ∧
      iterar l x = iterar l y + 3^(peso l y + 4)*k := by
  have h := identidad c
  have cp : Nat.Coprime (2^l) (3^peso l y) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
  have pr : Nat.Coprime 81 (2^l) := Nat.Coprime.pow_right _ (by decide)
  have u : 2^l ∣ 3^peso l y*(x-y) :=
    ⟨iterar l x-iterar l y,by rw [Nat.mul_sub,Nat.mul_sub]; omega⟩
  obtain ⟨k,hk⟩ := pr.mul_dvd_of_dvd_of_dvd (by omega : 81 ∣ x-y) (cp.dvd_of_dvd_mul_left u)
  have xk : x = y + 81*2^l*k := by omega
  refine ⟨k, xk, ?_⟩
  rw [xk, Nat.mul_add (3^_) y] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos l)
  rw [Nat.mul_add, Nat.pow_add,show 3^4=81 by decide]
  have v : 2^l*(3^peso l y*81*k)=3^peso l y*(81*2^l*k) := by ac_rfl
  rw [v, xk]
  omega

theorem corto {r x y l d w b : Nat} (t : r ≤ 1024*2^(l+d+8))
    (a : y ≤ x) (u : x%81 = y%81) (c : Coincide l x y)
    (q : b=0 ∨ b=1) (p : peso l y + b = w)
    (f : Enlace.En r (3^(14+b)) x) (g : Enlace.En r (3^(14+b)) y) :
    ∃ s < 2^d, iterar l x = iterar l y + 3^(w+3)*s := by
  obtain ⟨k,hk,xk⟩ := multiplicidad a u c
  rcases q with h | h <;> subst b
  · refine ⟨3*k, ?_, ?_⟩
    · have h := distanciaBaja t f g
      rw [hk, Nat.add_sub_cancel_left, Nat.pow_add, ← Nat.mul_assoc 81] at h
      rw [Nat.mul_left_comm] at h
      exact Nat.lt_of_mul_lt_mul_left h
    · rw [xk, ← p, Nat.add_zero, show peso l y + 4 = peso l y + 3 + 1 by omega,
          Nat.pow_succ, Nat.mul_assoc]
  · refine ⟨k, ?_, ?_⟩
    · have h := Enlace.distancia t (Or.inr rfl) f g
      rw [hk, Nat.add_sub_cancel_left, Nat.pow_add, ← Nat.mul_assoc 81] at h
      exact Nat.lt_of_mul_lt_mul_left h
    · rw [xk, ← p, Nat.add_assoc]

theorem inversa {q w m x y s : Nat} (a : q*3^(w+3)%m = 1)
    (h : x = y + 3^(w+3)*s) :
    (q*x)%m = (q*y+s)%m := by
  rw [h, Nat.mul_add, ← Nat.mul_assoc, Nat.add_mod, Nat.mul_mod (q*_), a, Nat.one_mul,
    Nat.mod_mod, ← Nat.add_mod]

-- Espaciado en la lista ordenada prolongada una vuelta.
theorem noCaben {u : Nat → Nat} {i g m d : Nat}
    (sep : ∀ j, u j + g ≤ u (j+m)) (h : 2^d ≤ g)
    (c : u (i+m) < u i+2^d) : False := by
  have := sep i
  omega

theorem rango {j k m N a b : Nat} (h : j<N) (w : a<m) (z : b<m)
    (t : m*j+a = m*k+b) : m*j+a < m*N ∧ j=k ∧ a=b := by
  have paso (x y : Nat) (p : x<y) : m*x+m ≤ m*y := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ p
  have := paso j N h
  have e : j=k := by
    rcases Nat.lt_trichotomy j k with v|v|v
    · have := paso j k v
      omega
    · exact v
    · have := paso k j v
      omega
  subst k
  omega

theorem mismo (x l : Nat) : Coincide l x x := by
  induction l generalizing x with
  | zero => exact True.intro
  | succ k ih => exact ⟨rfl,ih _⟩

theorem escala {N L : Nat} (h : N^2500 ≤ 2^(593*L)) :
    N^1000000 ≤ (2^L)^237200 := by
  have c := Nat.pow_le_pow_left h 400
  rw [← Nat.pow_mul,← Nat.pow_mul] at c
  rw [← Nat.pow_mul]
  exact Nat.le_trans c (Nat.pow_le_pow_right (by decide) (by omega))

theorem minimo {L r : Nat} (h : 276307 ≤ L) (u : 512*2^L < r) :
    2^276316 < r := by
  apply Nat.lt_of_le_of_lt _ u
  rw [show 512 = 2^9 by decide, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms reserva
#print axioms distanciaBaja
#print axioms multiplicidad
#print axioms corto
#print axioms inversa
#print axioms noCaben
#print axioms rango
#print axioms mismo
#print axioms escala
#print axioms minimo

end Franjas.Continuaciones
