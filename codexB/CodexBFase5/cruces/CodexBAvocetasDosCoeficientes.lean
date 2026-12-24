import CodexBAvocetasVentanaCiclica

/- Codex B · R657 · Avocetas. Una comparación de enteros grandes dentro de la ventana equivale exactamente a comparar las dos coordenadas de una firma finita. -/
namespace CodexBAvocetasDosCoeficientes
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasContraccion (bits tope)
open CodexBAvocetasVentanaCiclica
open CodexBAvocetasCorte (sube)
open CodexBPendientesImpares (Cita formula)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def firma (z k c p e i : ℕ) :=
  let x := clave z k c p
  (iterar i x,2^(k+e-i)*(3^peso i x*p))

def Comparte (z k c e p q : ℕ) :=
  ∃ i≤k+e, ∃ j≤k+e, firma z k c p e i=firma z k c q e j

def umbral (M P D : ℕ) := 2^(2*D+bits (M+P))

variable {M P D z c p q i j k e t r A B a b : ℕ}

theorem digitos (u : A<t) (v : B<t) :
    A+a*t=B+b*t ↔ A=B ∧ a=b := by
  constructor
  · intro h
    have g := congrArg (fun n=>n%t) h
    simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v] at g
    subst B
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h)⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem pequeno (l : z≤M) (v : c<2^e) (r : p≤P) (g : i≤k+e) :
    iterar i (clave z k c p)<umbral M P (k+e) := by
  have a : clave z k c p ≤ 2^(k+e)*(M+P) := by
    rw [clave,mul_add]
    exact Nat.add_le_add (l.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (Nat.mul_le_mul (by rw [pow_add];exact Nat.mul_le_mul_left _ v.le) r)
  calc
    _ ≤ 2^i * clave z k c p := sube ..
    _ ≤ 2^(k+e)*(2^(k+e)*(M+P)) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) g) a
    _ < 2^(k+e)*(2^(k+e)*2^bits (M+P)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (tope _) (by positivity)) (by positivity)
    _ = _ := by rw [umbral,pow_add _ _ (bits _),two_mul,pow_add _ (k+e) (k+e),←mul_assoc]

theorem dos (l : z≤M) (v : c<2^e) (r : p≤P) (s : q≤P) (h : umbral M P (k+e)≤t)
    (f : i≤k+e) (g : j≤k+e) :
    iterar i (lectura z k c p e t)=iterar j (lectura z k c q e t) ↔
    firma z k c p e i=firma z k c q e j := by
  simp only [lectura,firma,formula f,formula g,Prod.mk.injEq]
  exact digitos ((pequeno l v r f).trans_le h) ((pequeno l v s g).trans_le h)

theorem reduce (l : z≤M) (u : p≤P) (s : q≤P) (h : umbral M P (k+e)≤r/2^e) :
    Cita (k+e) (dato z k r p e) (dato z k r q e) ↔ Comparte z k (r%2^e) e p q := by
  have v := Nat.mod_lt r (by positivity : 0<2^e)
  constructor
  · rintro ⟨i,f,j,g,w⟩
    exact ⟨i,f,j,g,(dos l v u s h f g).mp w⟩
  rintro ⟨i,f,j,g,w⟩
  exact ⟨i,f,j,g,(dos l v u s h f g).mpr w⟩

end CodexBAvocetasDosCoeficientes
#print axioms CodexBAvocetasDosCoeficientes.digitos
#print axioms CodexBAvocetasDosCoeficientes.pequeno
#print axioms CodexBAvocetasDosCoeficientes.dos
#print axioms CodexBAvocetasDosCoeficientes.reduce
