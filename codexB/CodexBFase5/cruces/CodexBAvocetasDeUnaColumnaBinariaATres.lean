import CodexBAvocetasUnaReglaParaCuatroEntradas

/- Codex B · R1159 · Avocetas. Una preimagen impar transforma el paso dos elevado a k más uno por S en el paso tres por S. Los cuatro números avanzan juntos. -/
namespace CodexBAvocetasDeUnaColumnaBinariaATres
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel doble divide baja pisos resto)
variable {R : Regla}

theorem impar (l : 3*y+1=2*x) : T y=x := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

theorem transforma (g : Estable R) (l : 3*y+1=2^(k+1)*x)
    (f : Columna R (2^(k+1)*S) y) : Columna R (3*S) x := by
  apply resto (k:=k) g
  unfold Columna at *
  have e := g f
  rw [pow_succ',mul_assoc] at l
  have u (n : ℕ) : T (y+n*(2^(k+1)*S))=2^k*x+n*(2^k*(3*S)) := by
    apply impar
    rw [pow_succ']
    linear_combination l
  have a := u 1
  rw [one_mul,one_mul] at a
  rwa [impar l,a,u 2,u 3] at e

theorem preimagen (p : 0<x) (v : x<3*S) (h : 2^(k+1)*x%3=1) :
    0<2^(k+1)*x/3 ∧ 2^(k+1)*x/3<2^(k+1)*S ∧
    3*(2^(k+1)*x/3)+1=2^(k+1)*x := by
  have l := Nat.mul_lt_mul_of_pos_left v (show 0<2^(k+1) by positivity)
  rw [mul_left_comm] at l
  have m : 2≤2^(k+1)*x := by
    rw [pow_succ',mul_assoc]
    have : 0<2^k*x := by positivity
    omega
  omega

theorem digito (h : x%3^(a+1)=r) (k : ℕ) :
    2^(k+1)*x%3=2^(k+1)*r%3 ∧
    2^(k+1)*x/3%3^a=2^(k+1)*r/3%3^a := by
  obtain ⟨l,c⟩ : ∃l, x=r+3^(a+1)*l := ⟨x/3^(a+1),h ▸ Nat.mod_add_div x (3^(a+1)) |>.symm⟩
  have b : 2^(k+1)*x=2^(k+1)*r+3*(3^a*(2^(k+1)*l)) := by
    rw [c,pow_succ];ring
  rw [b,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),
    Nat.add_mul_mod_self_left]
  exact ⟨rfl,rfl⟩

end CodexBAvocetasDeUnaColumnaBinariaATres
#print axioms CodexBAvocetasDeUnaColumnaBinariaATres.impar
#print axioms CodexBAvocetasDeUnaColumnaBinariaATres.transforma
#print axioms CodexBAvocetasDeUnaColumnaBinariaATres.preimagen
#print axioms CodexBAvocetasDeUnaColumnaBinariaATres.digito
