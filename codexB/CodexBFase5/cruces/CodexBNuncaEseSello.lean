import CodexBPrimeroUnImpar

/- Codex B · R179. La cancelación grande es suficiente para
   bajar, pero no puede exigirse desde todos los orígenes.
   Tampoco sirve prolongar estas lecturas más allá del uno. -/
namespace CodexBNuncaEseSello
open Salidas (iterar)
open Reinicios (peso)
open CodexBDenominadorDelDibujo (comun margen salto)
open CodexBUnaSolaCancelacion (Sello)
open CodexBPrimeroUnImpar (impar primera despues ciclo)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x y m t n g b c : ℕ}
set_option maxHeartbeats 1500000

theorem resto (q : y<x) (u : c≤3*b*y) (a : 0<b) (r : 0<c)
    (f : g∣x-y) (k : g∣(3*x+1)*b-c) : g<(3*y+1)*b := by
  have v : g∣(3*y+1)*b-c := by
    have z : (3*y+1)*b-c=(3*x+1)*b-c-3*(x-y)*b := by
      rw [show (3*x+1)*b=(3*y+1)*b+3*(x-y)*b by
        have h : x=y+(x-y) := (Nat.add_sub_of_le q.le).symm
        conv_lhs => rw [h]
        ring]
      rw [Nat.sub_sub,Nat.add_sub_add_right]
    rw [z]
    exact Nat.dvd_sub k (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right f _) _)
  have w : 0<(3*y+1)*b-c := Nat.sub_pos_of_lt (by nlinarith)
  exact (Nat.le_of_dvd w v).trans_lt (by omega)

theorem bandas (r : 0<b) (a : (3*x+1)*b≤g^2) (u : g≤x) (l : g<c*b) :
    9*b<3*x+1 ∧ 3*x+1≤c*g ∧ 3*x+1<c*c*b := by
  have h := a.trans (Nat.pow_le_pow_left u 2)
  have s : 9*b<3*x+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3*x+1)
    nlinarith
  have d : 3*x+1 ≤ c*g := by
    apply Nat.le_of_mul_le_mul_right _ r
    calc
      _ ≤ _ := a
      _ ≤ g*(c*b) := by rw [pow_two];exact Nat.mul_le_mul_left _ l.le
      _ = _ := by ring
  have z : 0<c := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt l)
  exact ⟨s,d,d.trans_lt (by rw [mul_assoc];exact Nat.mul_lt_mul_of_pos_left l z)⟩

theorem entre (u : 9*2^t<2^m) : 16*2^t≤2^m := by
  have b : 2^(t+3)<2^m := by rw [pow_add];omega
  rw [show 16*2^t=2^(t+4) by rw [pow_add];ring]
  exact Nat.pow_le_pow_right (by decide) ((Nat.pow_lt_pow_iff_right (by decide)).mp b)

theorem no_cabe (e : 2^m=3*x+1) (v : x%2=1) (q : 2<x)
    (a : 2^m*2^t≤g^2) (f : g∣x-iterar t 1) (u : g<(3*iterar t 1+1)*2^t) : False := by
  have r := ciclo t
  have p : 0<2^t := by positivity
  have z := Nat.le_of_dvd (by have := r.1;omega : 0<x-iterar t 1) f
  rw [e] at a
  obtain ⟨s,h,k⟩ := bandas p a (by omega) u
  rw [←e] at s k
  have l := entre s
  rcases r.1 with t₁|t₂
  · rw [t₁] at k;omega
  rw [t₂] at h u f
  obtain ⟨j,d⟩ := f
  have g₁ : x-2=g := by
    by_cases o : 3≤j
    · have w := Nat.mul_le_mul_left g o
      omega
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega
  have c : 2^m<2^(t+5) := by rw [pow_add];omega
  have t₀ : 2^m≤16*2^t := by
    rw [show 16*2^t=2^(t+4) by rw [pow_add];ring]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).mp c))
  have := r.2
  omega

theorem ninguno (e : 2^m=3*x+1) (r : 2<x) (n : ℕ) : ¬Sello x n := by
  rcases le_total n m with l|l
  · exact primera e r l
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  rintro ⟨d,a⟩
  obtain ⟨f,b⟩ := despues e r t
  have u : iterar t 1<x := by have := (ciclo t).1;omega
  have k : comun (m+t) x∣2^(m+t)-3^peso (m+t) x := by
    rw [comun,margen,Nat.dist_comm,Nat.dist_eq_sub_of_le d.le]
    exact Nat.gcd_dvd_left _ _
  have v := CodexBUnaSolaCancelacion.factor (m+t) x
  rw [f,Nat.dist_comm,Nat.dist_eq_sub_of_le u.le] at v
  rw [pow_add] at a k
  rw [e] at k
  exact no_cabe e (impar e r) r a v (resto u b (by positivity) (by positivity) v k)

end CodexBNuncaEseSello
#print axioms CodexBNuncaEseSello.resto
#print axioms CodexBNuncaEseSello.bandas
#print axioms CodexBNuncaEseSello.entre
#print axioms CodexBNuncaEseSello.no_cabe
#print axioms CodexBNuncaEseSello.ninguno
