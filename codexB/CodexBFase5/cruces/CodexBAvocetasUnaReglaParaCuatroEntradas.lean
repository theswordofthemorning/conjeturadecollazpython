import CodexBAvocetasElPlazoDeLasSeisParejas

/- Codex B · R1158 · Avocetas. Se considera toda regla sobre cuatro entradas estable al avanzar un paso simultáneo. Una altura da todas las inferiores, incluso con plazo fijo. -/
namespace CodexBAvocetasUnaReglaParaCuatroEntradas
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

abbrev Regla := ℕ → ℕ → ℕ → ℕ → Prop

def Estable (R : Regla) :=
  ∀ ⦃a b c d⦄, R a b c d → R (T a) (T b) (T c) (T d)

def Columna (R : Regla) (S x : ℕ) := R x (x+S) (x+2*S) (x+3*S)

def Nivel (R : Regla) (S : ℕ) := ∀x, 0<x → x<S → Columna R S x

variable {R : Regla}

theorem doble (x : ℕ) : T (2*x)=x := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

theorem divide (g : Estable R) (f : Columna R (2*S) (2*x)) : Columna R S x := by
  unfold Columna at *
  have e := g f
  rw [←mul_add,show 2*x+2*(2*S)=2*(x+2*S) by ring,
    show 2*x+3*(2*S)=2*(x+3*S) by ring] at e
  simpa only [doble] using e

theorem baja (g : Estable R) (f : Nivel R (2*S)) : Nivel R S :=
  fun x u v=>divide g (f (2*x) (by omega) (by omega))

theorem pisos (g : Estable R) (f : Nivel R (2^d)) (l : n≤d) : Nivel R (2^n) := by
  induction d, l using Nat.le_induction with
  | base => exact f
  | succ d _ ih =>
    rw [pow_succ'] at f
    exact ih (baja g f)

theorem resto (g : Estable R) (f : Columna R (2^k*S) (2^k*x)) : Columna R S x := by
  induction k with
  | zero => simpa only [pow_zero,one_mul] using f
  | succ k ih =>
    rw [pow_succ',mul_assoc,mul_assoc] at f
    exact ih (divide g f)

end CodexBAvocetasUnaReglaParaCuatroEntradas
#print axioms CodexBAvocetasUnaReglaParaCuatroEntradas.doble
#print axioms CodexBAvocetasUnaReglaParaCuatroEntradas.divide
#print axioms CodexBAvocetasUnaReglaParaCuatroEntradas.baja
#print axioms CodexBAvocetasUnaReglaParaCuatroEntradas.pisos
#print axioms CodexBAvocetasUnaReglaParaCuatroEntradas.resto
