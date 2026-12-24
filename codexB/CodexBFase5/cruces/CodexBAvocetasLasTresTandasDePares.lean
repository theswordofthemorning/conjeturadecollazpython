import CodexBAvocetasLaFechaDelPrimerImpar

/- Codex B · R798 · Avocetas. Con exactamente dos impares la ecuación afín es suficiente además de necesaria. Los tres parámetros son los números de pares antes, entre y después. -/
namespace CodexBAvocetasLasTresTandasDePares
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuatroPorImpar (ceros)
open CodexBUnImparNoBasta (pares)
open CodexBAvocetasLaFechaDelPrimerImpar (separa cierra)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def tiempo (a b c : ℕ) := a+1+(b+1+c)
def Ecuacion (a b c x y : ℕ) := 9*x+3*2^a+2^(a+1+b)=2^tiempo a b c*y

variable {a b c x y j : ℕ}

theorem unica (v : 3*x+2^b=2^(b+1+c)*y) : Trazo (b+1+c) 1 x y := by
  rw [pow_add _ (b+1),mul_assoc] at v
  exact cierra (w:=0) v (ceros c y)

theorem ida (t : Trazo j 2 x y) : ∃ a b c, j=tiempo a b c ∧ Ecuacion a b c x y := by
  obtain ⟨a,k,z,h,e,v⟩ := separa (w:=1) t
  obtain ⟨b,c,s,r,u,f⟩ := separa (w:=0) v
  have d := pares f.2
  rw [f.1] at d
  subst s k
  refine ⟨a,b,c,h,?_⟩
  rw [Ecuacion,tiempo,pow_add _ (a+1) b,pow_add _ (a+1) (b+1+c),pow_add _ (b+1) c]
  linear_combination 3*e+2^(a+1)*u

theorem vuelta (h : Ecuacion a b c x y) : Trazo (tiempo a b c) 2 x y := by
  rw [Ecuacion,tiempo,pow_add _ (a+1) b,pow_add _ (a+1) (b+1+c),mul_assoc] at h
  have m : 2^(a+1)∣3*(3*x+2^a) := by
    have t : 3*(3*x+2^a)+2^(a+1)*2^b=2^(a+1)*(2^(b+1+c)*y) := by omega
    apply (Nat.dvd_add_iff_left (dvd_mul_right (2^(a+1)) (2^b))).mpr
    rw [t]
    exact dvd_mul_right ..
  obtain ⟨z,e⟩ := (Nat.Coprime.pow_left (a+1)
    (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left m
  refine cierra (w:=1) e (unica ?_)
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(a+1))
  rw [mul_add,mul_left_comm (2^(a+1)) 3,←e]
  omega

end CodexBAvocetasLasTresTandasDePares
#print axioms CodexBAvocetasLasTresTandasDePares.unica
#print axioms CodexBAvocetasLasTresTandasDePares.ida
#print axioms CodexBAvocetasLasTresTandasDePares.vuelta
