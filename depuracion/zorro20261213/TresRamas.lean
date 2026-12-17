/- Un solo árbol de bits alimenta varias comparaciones.
   Las ramas de una pausa pueden tener futuros diferentes. -/
import FasesDerecha
namespace TresRamas

-- Palabras que se mantienen a nivel estrictamente positivo sin pausas.
def vivos : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _+1 => 1
  | n+1, j+1 => vivos n j + vivos n (j+2)

-- Multiplicidad de una suma de signos igual a j, con j ≥ 0.
def final : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => 2*final n 1
  | n+1, j+1 => final n j + final n (j+2)

theorem cero (n : Nat) : vivos n 0 = 0 := by cases n <;> rfl

-- Reflexión en cero, por diferencias de dos niveles sucesivos.
theorem diferencia (n j : Nat) :
    vivos n (j+1) = vivos n j + final n j + final n (j+1) := by
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    cases j with
    | zero =>
      change vivos n 0 + vivos n 2 = 0 + 2*final n 1 + (final n 0 + final n 2)
      rw [cero]
      have u := ih 0
      rw [cero] at u
      have v := ih 1
      change vivos n 1 = 0 + final n 0 + final n 1 at u
      change vivos n 2 = vivos n 1 + final n 1 + final n 2 at v
      omega
    | succ j =>
      change vivos n (j+1) + vivos n (j+3) =
        vivos n j + vivos n (j+2) + (final n j + final n (j+2)) +
        (final n (j+1) + final n (j+3))
      have u := ih j
      have v := ih (j+2)
      change vivos n (j+3) = vivos n (j+2) + final n (j+2) + final n (j+3) at v
      omega

theorem central (n : Nat) : vivos n 1 = final n 0 + final n 1 := by
  simpa only [cero, Nat.zero_add] using diferencia n 0

theorem pausa (n j : Nat) : vivos (n+1) j ≤ 2*vivos n j := by
  induction n generalizing j with
  | zero => cases j with
    | zero => decide
    | succ j => cases j <;> simp only [vivos] <;> omega
  | succ n ih =>
    cases j with
    | zero => rw [cero, cero]; omega
    | succ j =>
      change vivos (n+1) j + vivos (n+1) (j+2) ≤ 2*(vivos n j + vivos n (j+2))
      have u := ih j
      have v := ih (j+2)
      omega

-- m cuenta las hojas buenas, con el mismo peso para cada palabra de n bits.
inductive Arbol : Nat → Nat → Nat → Prop where
  | toca (n) : Arbol n 0 0
  | fin (j) : Arbol 0 (j+1) 1
  | quieto {n j a b} : Arbol n (j+1) a → Arbol n (j+1) b →
      Arbol (n+1) (j+1) (a+b)
  | mueve {n j a b} : Arbol n j a → Arbol n (j+2) b →
      Arbol (n+1) (j+1) (a+b)

theorem minimo {n j m : Nat} (a : Arbol n j m) : vivos n j ≤ m := by
  induction a with
  | toca n => exact Nat.le_of_eq (cero n)
  | fin j => exact Nat.le_refl _
  | @quieto n j a b _ _ u v =>
    have h := pausa n (j+1)
    omega
  | mueve _ _ u v => exact Nat.add_le_add u v

-- En la posición i, después de la alineación, se cuentan los tres pesos
-- del sufijo. La segunda condición protege la tercera comparación.
theorem orden {e x y z : Nat} (xy : y < x+1) (yz : z+4 < y+e) :
    z+3 < x+e := by omega

-- Dos términos afines que coinciden en dos representantes distintos
-- necesariamente tienen la misma pendiente.
theorem unica {a b c d i j : Nat} (lt : i<j)
    (p : a+b*i=c+d*i) (q : a+b*j=c+d*j) : b=d := by
  apply Nat.eq_of_mul_eq_mul_right (show 0<j-i by omega)
  rw [Nat.mul_sub, Nat.mul_sub]
  omega

-- Los tres límites se miden desde las fechas propias de cada trayectoria.
theorem plazos {s a d W B : Nat} (e : s=d+a+1) (u : s≤W) (v : W+d+1≤B) :
    W-s≤B-s ∧ W-a≤B-s ∧ W-(a+1)≤B-s := by omega

-- Lectura de la separación por prefijos para certificados con intermediarios.
-- p,q son las fechas de partida en un reloj auxiliar, no necesariamente cero.
open Salidas
inductive Cadena (P : Nat) : Nat → Nat → Nat → Nat → Prop where
  | fin {x p} : p≤P → Cadena P x p x p
  | une {x y z p q r i j} :
      iterar i x=iterar j y → p+i=q+j → p+i≤P →
      Cadena P y q z r → Cadena P x p z r

theorem prolongar {P x p y q : Nat} (h : Cadena P x p y q) :
    iterar (P-p) x=iterar (P-q) y := by
  induction h with
  | fin => rfl
  | @une x y z p q r i j e f c _ ih =>
    have u := RelevoSiete.extender e (P-(p+i))
    rw [show i+(P-(p+i))=P-p by omega,show j+(P-(p+i))=P-q by omega] at u
    exact u.trans ih

theorem corte {P W x p y q : Nat} (h : Cadena P x p y q)
    (s : ∀ i j, i≤W → j≤W → iterar i x≠iterar j y) : W+min p q < P := by
  by_cases e : W+min p q < P
  · exact e
  · exact False.elim (s _ _ (by show P-p≤W; omega) (by show P-q≤W; omega) (prolongar h))

-- Control negativo de los ejemplos. Un sitio suficientemente bajo admite
-- un visitante anterior, aun cuando los tres grupos siguen separados.
theorem visitante {x k : Nat} (h : x%3≠0) (u : 64*x < 9*k+7) :
    ∃ i e, i%2=1 ∧ i<k ∧ 1≤e ∧ e≤6 ∧ 9*i+7=2^e*x ∧ iterar e (9*i+7)=x := by
  have c : ∃ e, 1≤e ∧ e≤6 ∧ 2^e*x%9=7 ∧ 2^e*x%2=0 ∧ 2^e*x≤64*x := by
    rcases (show x%9=8 ∨ x%9=4 ∨ x%9=2 ∨ x%9=1 ∨ x%9=5 ∨ x%9=7 by omega)
      with g|g|g|g|g|g
    · exact ⟨1,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨3,by omega⟩
    · exact ⟨4,by omega⟩
    · exact ⟨5,by omega⟩
    · exact ⟨6,by omega⟩
  obtain ⟨e,a,b,c,d,f⟩ := c
  let i := 2^e*x/9
  have eq : 9*i+7=2^e*x := by unfold i; omega
  refine ⟨i,e,by omega,by omega,a,b,eq,?_⟩
  rw [eq,Copa.dobles]

theorem margenes :
    3^200 < 2^317 ∧ 23^25 < 2^114 ∧
    4*2*1000*1000 > 262*22*125*11 ∧
    960200+16000+15*1585 < 1000000 := by decide +kernel

#print axioms diferencia
#print axioms central
#print axioms pausa
#print axioms minimo
#print axioms orden
#print axioms unica
#print axioms plazos
#print axioms prolongar
#print axioms corte
#print axioms visitante
#print axioms margenes
end TresRamas
