import CodexBMargenTotal
import CodexBFormulaUniversal

/- Codex B · Dentro de una forma reducida común, desde la primera
   fila positiva se conserva el orden completo de todas las rectas.
   Se ordenan por paso, y a igual paso por término constante. -/
namespace CodexBOrdenTotalAfin
open Salidas Reinicios CodexBMenorPaso CodexBBrechaRelativa CodexBMargenTotal
open CodexBFormulaUniversal CodexBPasoCualquiera
attribute [local irreducible] T iterar peso
variable {x y z m A B w d e n h k C : ℕ}

theorem techo (s : peso e y≤w) (t : iterar e y=z) (b : B=2^e*3^(w-peso e y)) :
    B*(z+1)≤3^w*(y+2^(e-peso e y)) := by
  have g := Nat.mul_le_mul_left (3^(w-peso e y)) (RelojPar.altos e y)
  rw [t,←mul_assoc,←mul_assoc (3^_),←pow_add,Nat.sub_add_cancel s,mul_comm (3^_) (2^e),←b] at g
  exact g

theorem inicial (g : Vale w) (p : Ruta z w x A) (q : Ruta z w y B)
    (v : A<B) : x<y+(B-A) := by
  have u := inferior p
  have h := inferior q
  by_cases l : z=0
  · rw [l,mul_zero] at u
    have t := Nat.le_mul_of_pos_left x (by positivity : 0<3^w)
    omega
  obtain ⟨d,_,_,a⟩ := p
  obtain ⟨e,t,s,b⟩ := q
  have i := techo s t b
  have j : 2^e≤escala (peso e y)*(B-A) := by
    rw [a,b] at v ⊢
    exact brecha g s v
  have r := cubre (CodexBTrazo.cota e y) s b j
  have m := Nat.mul_lt_mul_of_pos_right v (Nat.pos_of_ne_zero l)
  rw [mul_add B,mul_one,mul_add] at i
  apply Nat.lt_of_mul_lt_mul_left (a:=3^w)
  rw [mul_add]
  omega

theorem estricto (g : Vale w) (p : Ruta z w x A) (q : Ruta z w y B)
    (v : A<B) (l : 0<n) : x+A*n<y+B*n := by
  have t := inicial g p q v
  have s := Nat.le_mul_of_pos_right (B-A) l
  rw [Nat.sub_mul] at s
  omega

theorem orden (g : Vale w) (p : Ruta z w x A) (q : Ruta z w y B) (l : 0<n) :
    x+A*n<y+B*n ↔ A<B ∨ (A=B ∧ x<y) := by
  rcases lt_trichotomy A B with v|rfl|v
  · exact iff_of_true (estricto g p q v l) (.inl v)
  · simp
  exact iff_of_false (estricto g q p v l).not_gt (by omega)

theorem iguales (g : Vale w) (p : Ruta z w x A) (q : Ruta z w y B) (l : 0<n) :
    x+A*n=y+B*n ↔ x=y ∧ A=B := by
  have u := orden g p q l
  have v := orden g q p l
  omega

theorem socios (s : Vale (peso d m+h)) (a : Odd k) (b : ¬3∣k)
    (p : Socio m (2^d*(3^h*k)) x A) (q : Socio m (2^d*(3^h*k)) y B) (l : 0<n) :
    x+A*n<y+B*n ↔ A<B ∨ (A=B ∧ x<y) := by
  have f : 0<k := by have := Nat.odd_iff.mp a;omega
  obtain ⟨u,v,rfl⟩ := (lista a b).mp p
  obtain ⟨r,t,rfl⟩ := (lista a b).mp q
  rw [mul_assoc,mul_assoc,orden s v t (Nat.mul_pos f l)]
  exact or_congr ⟨fun h=>Nat.mul_lt_mul_of_pos_right h f,Nat.lt_of_mul_lt_mul_right⟩
    (and_congr_left' ⟨fun h=>congrArg (·*k) h,Nat.mul_right_cancel f⟩)

end CodexBOrdenTotalAfin
#print axioms CodexBOrdenTotalAfin.techo
#print axioms CodexBOrdenTotalAfin.inicial
#print axioms CodexBOrdenTotalAfin.estricto
#print axioms CodexBOrdenTotalAfin.orden
#print axioms CodexBOrdenTotalAfin.iguales
#print axioms CodexBOrdenTotalAfin.socios

