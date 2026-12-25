import CodexBAvocetasElRegresoDesdeElUnoTambienSeDeshace

/- Codex B · R2094 · Avocetas. El mismo parámetro recorre un mapa entero de visitas. Las condiciones locales bastan para transportar todos los arcos hasta el uno. -/
namespace CodexBAvocetasUnParametroParaTodoElMapa
open Salidas (iterar T sumar)
open Reinicios (peso)
open CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres (recta)
open CodexBAvocetasElRegresoDesdeElUnoTambienSeDeshace (anterior ciclo)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)

def sube (V : ℕ → ℕ) (t z : ℕ) := z+V z*t

def Fila (V : ℕ → ℕ) (P z : ℕ) :=
  0<z ∧ z<P ∧ P ∣ V z ∧ z*V 1≤V z

def Arco (V : ℕ → ℕ) (z : ℕ) :=
  2 ∣ V z ∧ 3^(z%2)*(V z/2)=V (T z)

def Carta (V : ℕ → ℕ) (P x h : ℕ) :=
  0<h ∧ iterar h x=1 ∧
  (∀d≤h,Fila V P (iterar d x)) ∧ (∀d<h,Arco V (iterar d x))

variable {P x y h z d k : ℕ} {V : ℕ → ℕ}

theorem avanza (a : Arco V z) (t : ℕ) :
    T (sube V t z)=sube V t (T z) := by
  have b := recta (d:=1) (A:=V z) a.1 z t
  have e : peso 1 z=z%2 := rfl
  rw [e,pow_one 2,a.2] at b
  exact b

theorem corre (a : Carta V P x h) (l : d≤h) (t : ℕ) :
    iterar d (sube V t x)=sube V t (iterar d x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [ultimo,ultimo,ih (by omega),avanza (a.2.2.2 d l)]

theorem termina (a : Carta V P x h) (t : ℕ) :
    iterar h (sube V t x)=1+V 1*t := by
  rw [corre a le_rfl,a.2.1,sube]

theorem recupera (a : Fila V P x) (t : ℕ) : sube V t x%P=x := by
  rw [sube,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left a.2.2.1 t),
    Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt a.2.1]

theorem iguales (a : Fila V P x) (b : Fila V P y) (t : ℕ) :
    sube V t x=sube V t y ↔ x=y := by
  constructor
  · intro p
    exact (recupera a t).symm.trans ((congrArg (·%P) p).trans (recupera b t))
  · exact congrArg (sube V t)

theorem antes (a : Carta V P x h) (p : z=1 ∨ z=2) : ∃d≤h,iterar d x=z := by
  rcases p with rfl|rfl
  · exact ⟨h,le_rfl,a.2.1⟩
  have u := a.1
  have v := a.2.1
  rw [show h=h-1+1 by omega,ultimo] at v
  exact ⟨h-1,by omega,anterior v⟩

end CodexBAvocetasUnParametroParaTodoElMapa
#print axioms CodexBAvocetasUnParametroParaTodoElMapa.avanza
#print axioms CodexBAvocetasUnParametroParaTodoElMapa.corre
#print axioms CodexBAvocetasUnParametroParaTodoElMapa.termina
#print axioms CodexBAvocetasUnParametroParaTodoElMapa.recupera
#print axioms CodexBAvocetasUnParametroParaTodoElMapa.iguales
#print axioms CodexBAvocetasUnParametroParaTodoElMapa.antes
