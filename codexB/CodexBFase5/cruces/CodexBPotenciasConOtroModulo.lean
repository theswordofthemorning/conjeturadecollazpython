import CodexBReglaDeEstados

/- Codex B · Variante de Vicuñas 508 con destino u prescrito.
   Se estabiliza un conjunto finito de residuos frente al aumento
   simultáneo de la precisión ternaria y de la fecha mínima. -/
namespace CodexBPotenciasConOtroModulo
open CodexBPasoTernario (ajusta)
open scoped Classical
variable {u h m q a k x y : ℕ}
set_option maxHeartbeats 1200000

def Posibles (u q h : ℕ) := {r : ℕ | ∃ i, h ≤ i ∧ 3^h∣2^i*u+1 ∧ 2^i*u%q=r}

theorem baja (e : h≤m) : Posibles u q m ⊆ Posibles u q h := by
  rintro r ⟨i,t,b,f⟩
  exact ⟨i,e.trans t,dvd_trans (Nat.pow_dvd_pow 3 e) b,f⟩

theorem estabiliza (u : ℕ) (p : 0<q) :
    ∃ h, 0<h ∧ ∀ m, h≤m → Posibles u q m=Posibles u q h := by
  have H : ∃ b, ∃ i, (Posibles u q (i+1)).ncard=b := ⟨_,0,rfl⟩
  obtain ⟨i,e⟩ := Nat.find_spec H
  refine ⟨i+1,by omega,?_⟩
  intro m l
  refine Set.eq_of_subset_of_ncard_le (baja l) ?_ ?_
  · rw [e]
    exact Nat.find_min' H ⟨m-1,by rw [show m-1+1=m by omega]⟩
  apply (Set.finite_Iio q).subset
  rintro r ⟨j,_,_,rfl⟩
  exact Nat.mod_lt _ p

theorem menos_uno (g : u%3≠0) (m B : ℕ) :
    ∃ i, B ≤ i ∧ 3^m∣2^i*u+1 := by
  cases m with
  | zero => exact ⟨B,le_rfl,by simp⟩
  | succ m =>
    have p : (3^(m+1)-1)%3≠0 := by
      have : 0<3^m := by positivity
      rw [pow_succ];omega
    obtain ⟨i,v,l,e⟩ := ajusta p g B (m+1)
    refine ⟨i,l,v+1,?_⟩
    rw [e,mul_add,mul_one]
    have : 0<3^(m+1) := by positivity
    omega

theorem misma (f : 3^m∣x+1) (g : 3^m∣y+1) : x ≡ y [MOD 3^m] :=
  Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr f).trans
    (Nat.modEq_zero_iff_dvd.mpr g).symm)

theorem seleccion (e : u%3≠0) (p : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q) :
    ∃ h r, 0<h ∧ ∀ a m B, 3^h∣a+1 → a ≡ r [MOD q] → h≤m →
      ∃ i, B ≤ i ∧ 2^i*u ≡ a [MOD 3^m*q] := by
  obtain ⟨h,l,g⟩ := estabiliza u p
  obtain ⟨i,t,b⟩ := menos_uno e h h
  refine ⟨h,2^i*u,l,?_⟩
  intro a m B r v z
  have d : a%3≠0 := by
    have w := dvd_trans (Nat.pow_dvd_pow 3 (show 1≤h by omega)) r
    rw [pow_one] at w
    omega
  obtain ⟨s,_,f⟩ := menos_uno d m 0
  have y : 3^h∣2^(s+i)*u+1 := by
    have j := (misma b r).mul_left (2^s)
    rw [←mul_assoc,←pow_add] at j
    exact Nat.modEq_zero_iff_dvd.mp ((j.add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_trans (Nat.pow_dvd_pow 3 z) f)))
  have Y : (2^(s+i)*u)%q∈Posibles u q (h+m+B+s) := by
    rw [g _ (by omega)]
    exact ⟨s+i,by omega,y,rfl⟩
  obtain ⟨j,a₁,a₂,a₃⟩ := Y
  have a₄ : 2^j*u ≡ 2^s*a [MOD 3^m*q] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul (c.pow_left m)).mp
    refine ⟨misma (dvd_trans (Nat.pow_dvd_pow 3 (by omega : m≤h+m+B+s)) a₂) f,?_⟩
    have t₁ : 2^j*u ≡ 2^(s+i)*u [MOD q] := a₃
    rw [pow_add,mul_assoc] at t₁
    exact t₁.trans (v.symm.mul_left _)
  obtain ⟨k,u₁⟩ := Nat.exists_eq_add_of_le (show s≤j by omega)
  rw [u₁,pow_add,mul_assoc] at a₄
  have cop : Nat.Coprime (3^m*q) (2^s) :=
    ((((by decide : Nat.Coprime 2 3).pow_right m).mul_right o).pow_left s).symm
  exact ⟨k,by omega,Nat.ModEq.cancel_left_of_coprime cop a₄⟩

end CodexBPotenciasConOtroModulo
#print axioms CodexBPotenciasConOtroModulo.estabiliza
#print axioms CodexBPotenciasConOtroModulo.menos_uno
#print axioms CodexBPotenciasConOtroModulo.seleccion
