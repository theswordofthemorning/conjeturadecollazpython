import CodexBAvocetasDemora

/- Codex B · R650 · Avocetas. Todo reloj que alcance la órbita del sufijo resuelto paga una pendiente adicional. La comparación usa potencias enteras. -/
namespace CodexBAvocetasPendiente
open Salidas (iterar)
open Reinicios (peso)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasDemora
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {x b h d e a r q u v : ℕ}

theorem compara (s : 0<r) (c : 2^a≤3^r) (g : 3^u<2^v) : a*u<r*v := by
  have z : 2^(a*u)<2^(r*v) := calc
    _ = (2^a)^u := pow_mul ..
    _ ≤ (3^r)^u := Nat.pow_le_pow_left c u
    _ = (3^u)^r := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ < (2^v)^r := Nat.pow_lt_pow_left g s.ne'
    _ = _ := by rw [←pow_mul,Nat.mul_comm]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp z

theorem importe (l : iterar h x=1) (p : 0<b) (s : 0<r) (c : 2^a≤3^r)
    (t e : ℕ) (g : Cita (h+t+e) x (x+2^(h+t)*b)) :
    a*(peso h x+t/2+t%2)<r*(e+(h+1)) :=
  compara s c (margen l p t e g)

theorem pago (l : iterar h x=1) (p : 0<b) (z : h≤d) (f : d≤q)
    (g : Cita q x (x+2^d*b)) :
    95*d+84*peso h x<53*q+95*h+53 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le z
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le f
  have a := importe l p (by decide : 0<53) (by decide +kernel : 2^84≤3^53) t e g
  omega

theorem tarde (l : iterar h x=1) (p : 0<b) (z : h≤d)
    (u : 53*q+95*h+53≤95*d+84*peso h x) (v : 53*d+95*h+53≤95*d+84*peso h x) :
    ¬ Cita q x (x+2^d*b) := by
  intro g
  have a := pago l p z (le_max_left d q) (amplia g (le_max_right ..))
  omega

end CodexBAvocetasPendiente
#print axioms CodexBAvocetasPendiente.compara
#print axioms CodexBAvocetasPendiente.importe
#print axioms CodexBAvocetasPendiente.pago
#print axioms CodexBAvocetasPendiente.tarde
