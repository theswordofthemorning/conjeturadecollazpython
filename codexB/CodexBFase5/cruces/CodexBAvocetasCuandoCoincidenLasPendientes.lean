import CodexBAvocetasElDeterminantePequeno

/- Codex B · R821 · Avocetas. Si los coeficientes del paso de la progresión coinciden en la segunda pareja, su desfase vale cero o uno. La comparación se puede hacer en los últimos cuatro pasos. -/
namespace CodexBAvocetasCuandoCoincidenLasPendientes
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasLosTresOrigenes (Origen temprana)
open CodexBAvocetasLosTresPesosDelFiltro (tramo mismo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasContraccion (positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasLosDosRelojesFinales
open CodexBAvocetasCuatroEnProgresion (Cuatro)
variable {K w x p q r s t : ℕ}

def Igual (K w x r s t : ℕ) :=
  3^peso (K+4) (rama K w x r)*r=2^(K+4-t)*3^peso t (rama K w x s)*s

def Local (y v r s m : ℕ) :=
  iterar 4 (y+v*r)=iterar (4-m) (y+v*s) ∧
  3^peso 4 (y+v*r)*r=2^m*3^peso (4-m) (y+v*s)*s

theorem datos (a : Orden p q r s) :
    0≤p ∧ p≤3 ∧ q≤3 ∧ r≤3 ∧ s≤3 ∧ p≠q ∧ p≠r ∧ p≠s ∧ q≠r ∧ q≠s ∧ r≠s := by
  unfold Orden Cuatro at a
  omega

theorem limites {b m v : ℕ} (u : r≤3) (g : r≠s)
    (e : 3^b*r=2^m*3^v*s) : 0<r ∧ 0<s ∧ m≤1 := by
  have l : 0<r := by
    by_contra! a
    obtain rfl : r=0 := by omega
    rw [mul_zero] at e
    have z : 0<s := by omega
    exact (show 0<2^m*3^v*s by positivity).ne e
  have z : 0<s := by
    by_contra! a
    obtain rfl : s=0 := by omega
    rw [mul_zero] at e
    exact (show 0<3^b*r by positivity).ne' e
  refine ⟨l,z,?_⟩
  by_contra! h
  have d : 4∣3^b*r := by
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _) _
  have := ((by decide : Nat.Coprime 4 3).pow_right b).dvd_of_dvd_mul_left d
  omega

theorem desfase (a : Orden p q r s) (e : Igual K w x r s t) :
    0<r ∧ 0<s ∧ K+4-t≤1 := by
  obtain ⟨_,_,_,b,_,_,_,_,_,_,c⟩ := datos a
  exact limites b c e

theorem reduce (h : Caso K w x p q r s t) (e : Igual K w x r s t) :
    Local (iterar K x) (Q K w x) r s (K+4-t) := by
  obtain ⟨_,_,u⟩ := desfase h.orden e
  have l := h.tiempo
  have d : t=K+(4-(K+4-t)) := by omega
  constructor
  · have b := h.segunda
    conv_rhs at b => rw [d]
    rwa [Salidas.sumar,Salidas.sumar,traslada,traslada] at b
  unfold Igual at e
  conv_rhs at e =>
    lhs
    rhs
    arg 2
    rw [d]
  rw [pesa,pesa,pow_add,pow_add] at e
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^peso K x)
  linear_combination e

end CodexBAvocetasCuandoCoincidenLasPendientes
#print axioms CodexBAvocetasCuandoCoincidenLasPendientes.datos
#print axioms CodexBAvocetasCuandoCoincidenLasPendientes.limites
#print axioms CodexBAvocetasCuandoCoincidenLasPendientes.desfase
#print axioms CodexBAvocetasCuandoCoincidenLasPendientes.reduce
