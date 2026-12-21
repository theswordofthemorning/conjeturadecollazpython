import Ciudad

/-!
  Un sitio en la franja [n,2n) se reúne con su mitad entera al
  terminar el bloque de p impares y dos pares. La altura se mantiene
  a partir de p=4, sin cota superior sobre p.
-/
namespace TrasCorte
open Salidas Cimas SegundaVuelta

variable {n x y v p q s j : ℕ}

theorem cuarta (hp : 4≤p) : 4*2^p ≤ 3^p := by
  induction p,hp using Nat.le_induction with
  | base => decide +kernel
  | succ p _ ih =>
    rw [pow_succ,pow_succ,←mul_assoc]
    omega

theorem mitad (hp : 0<p) (hx : x+1=2^p*q) (hq : 3^p*q%4=1) :
    iterar (p+1) x ≠ iterar p (x/2) ∧
    iterar (p+2) x = iterar (p+1) (x/2) := by
  cases p with
  | zero => omega
  | succ i =>
    rw [pow_succ',mul_assoc] at hx hq
    have hv : x/2+1=2^i*q := by omega
    have he : T x+1=3*(x/2+1) := by unfold T; split <;> omega
    have e := primero hv he (by omega)
    exact ⟨Ne.symm e.1,e.2.symm⟩

theorem alta (hp : 4≤p) (hx : x+1=2^p*q) : Alta x x (p+2) := by
  have h := subida p x q hx
  have c := Nat.mul_le_mul_right q (cuarta hp)
  rw [mul_assoc,←hx] at c
  exact (unosAltos hx).sigue rfl (tolera (by omega))

def Cita (n y e p : ℕ) : Prop :=
  let x := iterar e y
  let m := x/2
  0<m ∧ m<n ∧ n≤x ∧ x<2*n ∧
  Alta n y (e+(p+2)) ∧
  iterar (e+(p+1)) y ≠ iterar p m ∧
  iterar (e+(p+2)) y = iterar (p+1) m

theorem citar (hp : 4≤p) (hi : Alta n y j) (he : iterar j y=x)
    (ha : n≤x) (hb : x<2*n) (hx : x+1=2^p*q) (hq : 3^p*q%4=1) :
    Cita n y j p := by
  obtain ⟨h1,h2⟩ := mitad (show 0<p by omega) hx hq
  have hq0 : 0<q := by
    by_contra b
    rw [show q=0 by omega,mul_zero] at hx
    omega
  have m := Nat.mul_le_mul_left (2^p) (show 1≤q by omega)
  have v : 2^4 ≤ 2^p := Nat.pow_le_pow_right (by decide) hp
  rw [mul_one] at m
  unfold Cita
  dsimp only
  rw [he]
  refine ⟨by omega,by omega,ha,hb,hi.sigue he ((alta hp hx).menor ha),?_,?_⟩
  · rw [sumar,he]
    exact h1
  · rw [sumar,he]
    exact h2

theorem Cita.desde (hc : Cita n y j p) (h : ℕ) (he : iterar h n=y) :
    Socio n := by
  obtain ⟨hm,hm',_,_,_,_,ht⟩ := hc
  exact ⟨_,hm,hm',h+(j+(p+2)),p+1,by rw [sumar,he,ht]⟩

#print axioms mitad
#print axioms alta
#print axioms citar
#print axioms Cita.desde
end TrasCorte
