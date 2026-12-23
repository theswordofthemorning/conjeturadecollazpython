import CodexBCuatroViajeros

/- Codex B · Hasta un presupuesto de impares determinado por el
   origen, se clasifican todos los viajeros menores, con sus fechas. -/
namespace CodexBUnicaEnLaCapa
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBImpulsoDelUltimo (racha)
open CodexBCuatroViajeros
open CodexBPrimeraTrasLaRacha (altura)
open CodexBVisita (paso)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {m b x y v i j : ℕ}
set_option maxHeartbeats 2800000

theorem alto (t : 5≤m) (u : 2^m∣x+1) : 6*x < iterar m x := by
  obtain ⟨c,a⟩ := u
  have e := ImparesSocio.racha a
  have h : 6*2^m≤3^m := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
    rw [pow_add,pow_add,←mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have f := Nat.mul_le_mul_right c h
  rw [mul_assoc] at f
  omega

theorem anteriores (p : 4∣x) (q : 9∣x+1) (g : 3*v+2=x)
    (e : iterar 2 y = iterar 2 x) :
    y=x ∨ (y=v ∧ peso 2 y=1) := by
  simp only [T,iterar,peso] at e ⊢
  split_ifs at e ⊢ <;> omega

theorem clasifica (t : 5≤m) (u : 2^m∣x+1) (d : 4∣iterar m x)
    (e : x=origen b v) (q : y<x)
    (f : iterar j y = iterar (m+2) x) (c : peso j y≤m+b) :
    Cuatro x m y j := by
  have g := alto t u
  have h := (altura (by omega : 0<m) u).2
  have a : 9∣iterar m x+1 :=
    dvd_trans (Nat.pow_dvd_pow 3 (by omega : 2≤m)) (CodexBPosicionDeLaMitad.trazo u le_rfl)
  rw [sumar] at f
  have r : 2≤j := by
    by_contra! z
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      simp only [iterar,T] at f <;> split_ifs at f <;> omega
  obtain ⟨n,l⟩ := Nat.exists_eq_add_of_le r
  rw [add_comm] at l
  rw [l,sumar] at f
  rw [l,Cota.sumaPeso] at c
  rw [l]
  obtain ⟨k,w⟩ := Nat.exists_eq_add_of_le (by omega : 4≤m)
  rw [add_comm] at w
  rcases anteriores d a h f with r|⟨r,s⟩
  · rw [w] at u r
    have := frente e u q r
    omega
  rw [show m-1=k+3 by omega] at r
  rw [w] at u ⊢
  exact lado e u q r (by omega)

theorem fecha (t : 5≤m) (u : 2^m∣x+1) (d : 4∣iterar m x)
    (e : x=origen b v) (q : y<x) (l : i≤m+2)
    (f : iterar j y = iterar i x) (c : peso j y≤peso i x+b) : i=m+2 := by
  obtain ⟨k,w⟩ := Nat.exists_eq_add_of_le (by omega : 4≤m)
  rw [add_comm] at w
  rcases le_or_gt i m with s|s
  · obtain ⟨r,a⟩ := Nat.exists_eq_add_of_le s
    have g : iterar (j+r) y = iterar (k+4) x := by rw [←w,a,sumar,sumar,f]
    have b₁ : peso (j+r) y≤k+4+b := by
      rw [Cota.sumaPeso]
      have := Cota.tope r (iterar j y)
      have := Cota.tope i x
      omega
    rw [w] at u
    exact (b₁.not_gt (frente e u q g)).elim
  by_contra z
  rw [show i=m+1 by omega] at f c
  have g := alto t u
  have h := (altura (by omega : 0<m) u).1
  cases j with
  | zero => rw [iterar,paso,T] at f;split_ifs at f <;> omega
  | succ j =>
    rw [paso,paso,T,T] at f
    have f₁ : iterar j y = iterar m x := by split_ifs at f <;> omega
    rw [Cota.sumaPeso j,Cota.sumaPeso m,f₁] at c
    have := Cota.tope m x
    rw [w] at u f₁
    have := frente e u q f₁
    omega

theorem unica (t : 5≤m) (u : 2^m∣x+1) (d : 4∣iterar m x)
    (e : x=origen b v) (p : viajero y) (q : y<x) (l : i≤m+2)
    (f : iterar j y = iterar i x) (c : peso j y≤peso i x+b) :
    i=m+2 ∧ y=x/2 ∧ j=m+1 := by
  have a := fecha t u d e q l f c
  subst i
  have h : peso (m+2) x=m := by
    rw [Cota.sumaPeso,(racha u le_rfl).2]
    simp only [peso,T]
    split_ifs <;> omega
  rw [h] at c
  have g := CodexBDosHuecosDeTritos.restos p
  have z := clasifica t u d e q f c
  have w : 4∣x+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2≤m)) u
  unfold Cuatro at z
  omega

end CodexBUnicaEnLaCapa
#print axioms CodexBUnicaEnLaCapa.alto
#print axioms CodexBUnicaEnLaCapa.clasifica
#print axioms CodexBUnicaEnLaCapa.fecha
#print axioms CodexBUnicaEnLaCapa.unica
