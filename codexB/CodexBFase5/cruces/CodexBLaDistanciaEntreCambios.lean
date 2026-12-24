import CodexBUnBitDecideLaPareja

/- Codex B · R339. Cruce con la propuesta de Astra. Dos periodos medidos sobre una misma tira. El máximo común divisor extiende el tramo prohibido. -/
namespace CodexBLaDistanciaEntreCambios
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : ℕ → ℕ} {x y z i j k m n p q r t a b u v h g : ℕ}
set_option maxHeartbeats 2150000

theorem puente (e : ∀ v<b, s v=s (a+1+v)) (f : ∀ v<a+1, s v=s (b+1+v)) :
    s b=s (a+1+b) := by
  have k : Igual s 0 (0+(b+1)) (a+1) := by
    intro i l
    simp only [zero_add]
    exact f i l
  have w := traslada k (Nat.zero_le (a+1)) (by omega)
  have eq (r : ℕ) (h : r≤b) : suma s (a+1) r=suma s 0 r := by
    induction r with
    | zero => rfl
    | succ r ih => rw [suma,suma,ih (by omega),zero_add,e r h]
  rw [suma,suma,eq b le_rfl,zero_add] at w
  omega

theorem cruza (l : i<j) (r0 : r<t) (m0 : j≤t)
    (w : Igual s i j n) (z : s (i+n)≠s (j+n)) (v0 : Igual s r t (n+1))
    (g₀ : 0<g) (g₁ : g∣j-i) (g₂ : g∣t-r) : n+min i r+g<t := by
  by_contra! h
  obtain ⟨A,u⟩ := g₁
  obtain ⟨B,v⟩ := g₂
  cases A with
  | zero => rw [mul_zero] at u;omega
  | succ a =>
    cases B with
    | zero => rw [mul_zero] at v;omega
    | succ b =>
      have e : j = i+g*(a+1) := by omega
      have f : t=r+g*(b+1) := by omega
      rw [mul_add,mul_one] at v u
      let X := i+n-g*b
      have d : X+g*b = i+n := by unfold X;omega
      have o : i≤X ∧ r≤X := by unfold X;omega
      let L := fun l : ℕ=>s (X+g*l)
      have c : ∀ k<b, L k=L (a+1+k) := by
        intro k k0
        have y := Nat.mul_lt_mul_of_pos_left k0 g₀
        have b0 := w (X+g*k-i) (by omega)
        unfold L
        rw [mul_add g (a+1),show X+g*k = i+(X+g*k-i) by omega,
          show X+(g*(a+1)+g*k)=j+(X+g*k-i) by omega]
        exact b0
      have b0 : ∀ k<a+1, L k=L (b+1+k) := by
        intro k k0
        have y := Nat.mul_le_mul_left g (by omega : k≤a)
        have b1 := v0 (X+g*k-r) (by omega)
        unfold L
        rw [mul_add g (b+1),show X+g*k=r+(X+g*k-r) by omega,
          show X+(g*(b+1)+g*k)=t+(X+g*k-r) by omega]
        exact b1
      have z₀ := puente c b0
      unfold L at z₀
      rw [d,mul_add g (a+1),show X+(g*(a+1)+g*b)=j+n by omega] at z₀
      exact z z₀

theorem intervalo (l : i<j) (r0 : r<t) (m0 : j≤t)
    (w : Igual s i j n) (z : s (i+n)≠s (j+n)) (v0 : Igual s r t (n+1)) :
    n+min i r+Nat.gcd (j-i) (t-r)<t := by
  exact cruza l r0 m0 w z v0 (Nat.gcd_pos_of_pos_left _ (by omega))
    (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

end CodexBLaDistanciaEntreCambios
#print axioms CodexBLaDistanciaEntreCambios.puente
#print axioms CodexBLaDistanciaEntreCambios.cruza
#print axioms CodexBLaDistanciaEntreCambios.intervalo
