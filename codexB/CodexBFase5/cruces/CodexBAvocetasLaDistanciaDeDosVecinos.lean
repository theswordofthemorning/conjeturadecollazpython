import CodexBAvocetasUnTramoDaTodoElTablero

/- Codex B · R1030 · Avocetas. Tras igualar las pendientes, los destinos de dos vecinos distan menos de dos veces la potencia de tres mayor, aunque crucen una potencia de dos. -/
namespace CodexBAvocetasLaDistanciaDeDosVecinos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas anade todas)
variable {H W L M C D : ℕ}

def Juntos (d x y : ℕ) := peso d x=peso d y ∧ iterar d x=iterar d y

def Cerca (x y : ℕ) := x≤y+1 ∧ y≤x+1

theorem cota (x d : ℕ) : 3^peso d x*(x/2^d)≤ iterar d x := by
  have l := alzar d (x%2^d) (x/2^d)
  rw [Nat.mod_add_div] at l
  rw [l.2,l.1]
  omega

theorem unitario (t : 0<peso d x) : iterar d x%3≠0 := by
  have l := alzar d (x%2^d) (x/2^d)
  rw [Nat.mod_add_div] at l
  have f : Firma d (x%2^d) (peso d x) (iterar d (x%2^d)) :=
    ⟨Nat.mod_lt _ (by positivity),l.2.symm,rfl⟩
  have u := unidad f t
  have e := (Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (tres t)) (x/2^d)))
  rw [l.1,←l.2]
  omega

theorem parte (e : x≤y+1) (d : ℕ) : x/2^d≤y/2^d+1 := by
  have p : 0<2^d := by positivity
  have a : x/2^d≤(y+2^d)/2^d := Nat.div_le_div_right (by omega)
  rwa [Nat.add_div_right _ p] at a

theorem distancia (e : Cerca x y) (t : a+peso d x=peso d y) :
    3^a*iterar d x < iterar d y+2*3^peso d y ∧
    iterar d y<3^a*iterar d x+2*3^peso d y := by
  have v := Nat.mul_le_mul_left (3^a) (cota x d)
  have u := Nat.mul_lt_mul_of_pos_left (suelo d x) (by positivity : 0<3^a)
  rw [←mul_assoc,←pow_add,t] at v
  rw [←mul_assoc (3^a) (3^_),←pow_add,t,Nat.mul_succ] at u
  have p := Nat.mul_le_mul_left (3^peso d y) (parte e.1 d)
  have q := Nat.mul_le_mul_left (3^peso d y) (parte e.2 d)
  have r := suelo d y
  have s := cota y d
  rw [Nat.mul_succ] at p q r
  omega

end CodexBAvocetasLaDistanciaDeDosVecinos
#print axioms CodexBAvocetasLaDistanciaDeDosVecinos.cota
#print axioms CodexBAvocetasLaDistanciaDeDosVecinos.unitario
#print axioms CodexBAvocetasLaDistanciaDeDosVecinos.parte
#print axioms CodexBAvocetasLaDistanciaDeDosVecinos.distancia
