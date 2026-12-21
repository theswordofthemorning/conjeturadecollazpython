import VentanaCritica

/- Si se termina prematuramente en las filas 18 o 17, se cobra
   como máximo d*m por bloque restante. Al inicio se usa el corte
   fuerte, que siempre permite ese pago. -/
namespace Visitas
open Salidas Reinicios TablaCritica
noncomputable section
variable {m b i j x : ℕ}

def Alternativa (m i b j x : ℕ) : Prop :=
  Objetivo m i b j x ∨
    (16 < i ∧ -((i:ℝ)-16)*(d*m) ≤ saldo j (iterar b x))

theorem repetir (r : Regular m x) (e : i≤18) (a : b≤(19-i)*m)
    (h : Record b x) (f : perdida (b+j) x ≤ (m:ℝ)+500) :
    Alternativa m i b j x := by
  induction i generalizing b j with
  | zero => exact Or.inl (terminal f (.inl rfl))
  | succ i ih =>
    by_cases g : 0≤ancho m b x
    · have v := r b (a.trans (Nat.mul_le_mul_right m (by omega))) h g
      have lm := cabe h m
      rcases Nat.le_total j (largo m b x) with l|l
      · by_cases k : i<16
        · exact Or.inl (pronto h v k g l)
        · have p : (17:ℝ) ≤ ↑(i+1:ℕ) := by exact_mod_cast (show 17 ≤ i+1 by omega)
          have z : 0 ≤ d*m := by unfold d; positivity
          have t := mul_le_mul_of_nonneg_right p z
          exact Or.inr ⟨by omega,by linarith only [t,sin_corte v l]⟩
      · obtain ⟨q,t⟩ := toma (largo m b x) (iterar b x)
        obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (t.1.trans l)
        have p : b+q ≤ (19-i)*m := by
          rw [show 19-i=19-(i+1)+1 by omega,add_mul,one_mul]
          exact Nat.add_le_add a (t.1.trans lm)
        rw [←Nat.add_assoc] at f
        rcases ih (by omega) p (concatenado h t) f with u|⟨z,u⟩
        · exact Or.inl (aplica t v (by omega) u)
        · right
          rw [Salidas.sumar] at u
          rw [une_saldo,Nat.cast_succ]
          exact ⟨by omega,by linarith only [sin_corte v t.1,u]⟩
    · exact Or.inl (terminal f (.inr (le_of_not_ge g)))

theorem general (r : Regular m x) (p : m≤2*j)
    (f : perdida j x ≤ (m:ℝ)+500) :
    (69/10000:ℝ)*m - 519 ≤ saldo j x := by
  have z : ancho m 0 x=m := by rw [ancho,cero,sub_zero]
  have a : largo m 0 x=m := by rw [largo,z,Nat.floor_natCast]
  have v := r 0 (by omega) (origen _) (by rw [z]; positivity)
  rw [a,iterar] at v
  have mn : 0≤(m:ℝ) := Nat.cast_nonneg _
  rcases Nat.le_total j m with u|u
  · have k := corto v u
    have g : (m:ℝ) ≤ 2*j := by exact_mod_cast p
    unfold d at k
    linarith only [k,g,mn]
  · obtain ⟨q,h⟩ := toma m x
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (h.1.trans u)
    have d1 : Record q x := fun i l => h.2 i (l.trans h.1)
    have d2 : q≤(19-18)*m := by simpa using h.1
    rcases repetir r (by decide : 18≤18) d2 d1 f with g|⟨_,g⟩
    · have w : Objetivo m 18 (0+q) n x := by simpa using g
      have k : Pico (largo m 0 x) q (iterar 0 x) := by rwa [a,iterar]
      have y : Ventana m (largo m 0 x) (iterar 0 x) := by rwa [a,iterar]
      have l := aplica k y (by decide : 18<19) w
      rw [Objetivo,z,iterar] at l
      have b := mul_le_mul_of_nonneg_right TablaCritica.saldo.le mn
      norm_num only [Nat.cast_ofNat] at l
      linarith only [l,b,mn]
    · have k := primer_corte v h
      rw [une_saldo]
      norm_num only [Nat.cast_ofNat,d] at k g
      linarith only [g,k,mn]

theorem larga_siracusa (r : Regular m x) (p : m≤2*j) (t : 300000≤m)
    (f : perdida j x ≤ (m:ℝ)+500) (o : x%2=1) (u : iterar j x%2=1) :
    delta * peso j x + (m:ℝ)/200 < unos j x := by
  have g := general r p f
  rw [impar o u] at g
  have z : (300000:ℝ)≤m := by exact_mod_cast t
  linarith only [g,z]

end
end Visitas

#print axioms Visitas.repetir
#print axioms Visitas.general
#print axioms Visitas.larga_siracusa
