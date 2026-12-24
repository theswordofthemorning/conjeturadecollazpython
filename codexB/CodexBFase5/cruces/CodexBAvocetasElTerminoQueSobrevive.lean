import CodexBAvocetasUnSoloPasoEntreLlegadas

/- Codex B · R1059 · Avocetas. La única entrada externa es una estimación de sumas de unidades con primos dos y tres, enunciada como hipótesis explícita. Se separan los sumandos por divisibilidad binaria. -/
namespace CodexBAvocetasElTerminoQueSobrevive
open CodexBAvocetasElDeterminantePequeno (det)
variable {X Y Z U D C P A L B V : ℤ} {a b m n p q r s : ℕ}

def Unidad (X : ℤ) := X=0 ∨ ∃ m n : ℕ, |X|=2^m*3^n
def Visible (X Y Z U : ℤ) :=
  ∀ y z u, (y=0 ∨ y=Y) → (z=0 ∨ z=Z) → (u=0 ∨ u=U) → X+y+z+u≠0
def Sumas (C : ℤ) :=
  0<C ∧ ∀ X Y Z U, Unidad X → Unidad Y → Unidad Z → Unidad U →
    Visible X Y Z U → |X|^31≤C*|X+Y+Z+U|^32

def Nivel (X : ℤ) (m : ℕ) := 2^m∣X ∧ ¬2^(m+2)∣X

theorem tres (n : ℕ) : (3:ℤ)^n%4=1 ∨ (3:ℤ)^n%4=3 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ];omega

theorem termino (g : X=D*2^m*3^n) (e : 1≤|D|) (h : |D|≤3) :
    Unidad X ∧ Nivel X m ∧ 2^m*3^n≤|X| := by
  have v : |X|=|D| *2^m*3^n := by
    rw [g,abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^m),
      abs_of_pos (by positivity : (0:ℤ)<3^n)]
  refine ⟨.inr ?_,⟨?_,?_⟩,?_⟩
  · rcases (show |D|=1 ∨ |D|=2 ∨ |D|=3 by omega) with a|a|a
    · exact ⟨m,n,by rw [v,a,one_mul]⟩
    · exact ⟨m+1,n,by rw [v,a,pow_succ']⟩
    exact ⟨m,n+1,by rw [v,a,pow_succ'];ring⟩
  · exact ⟨D*3^n,by rw [g];ring⟩
  · rintro ⟨k,f⟩
    rw [g,pow_add] at f
    have a : D*3^n=4*k := by
      apply mul_left_cancel₀ (by positivity : (2:ℤ)^m≠0)
      calc
        _ = D*2^m*3^n := by ring
        _ = _ := f.trans (by ring)
    have z := tres n
    have dl := (abs_le.mp h).1
    have dh := (abs_le.mp h).2
    interval_cases D <;> norm_num at a e <;> omega
  rw [v,mul_assoc]
  exact le_mul_of_one_le_left (by positivity) e

theorem cubre (h : Nivel X m) (l : n≤m) (t : Y=0 ∨ Y=X) : (2:ℤ)^n∣Y := by
  rcases t with rfl|rfl
  · exact dvd_zero _
  exact (pow_dvd_pow 2 l).trans h.1

theorem primero (h : Nivel X n) (y : (2:ℤ)^(n+2)∣Y)
    (z : (2:ℤ)^(n+2)∣Z) (u : (2:ℤ)^(n+2)∣U) : Visible X Y Z U := by
  intro i j k a b c e
  have t {v w : ℤ} (l : (2:ℤ)^(n+2)∣v) (g : w=0 ∨ w=v) : (2:ℤ)^(n+2)∣w :=
    g.elim (fun q=>q.symm ▸ dvd_zero _) (fun q=>q.symm ▸ l)
  apply h.2
  rw [show X= -(i+j+k) by omega]
  exact dvd_neg.mpr (dvd_add (dvd_add (t y a) (t z b)) (t u c))

end CodexBAvocetasElTerminoQueSobrevive
#print axioms CodexBAvocetasElTerminoQueSobrevive.tres
#print axioms CodexBAvocetasElTerminoQueSobrevive.termino
#print axioms CodexBAvocetasElTerminoQueSobrevive.cubre
#print axioms CodexBAvocetasElTerminoQueSobrevive.primero
