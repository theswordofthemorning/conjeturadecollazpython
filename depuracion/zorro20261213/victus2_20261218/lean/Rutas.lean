import Series
/-!
Verificador de las palabras del laboratorio. En este módulo un color
no distingue necesariamente una sola órbita. No se usan muestreos ni
una cota numérica de congestión. Cada consulta vive en una progresión
afín de pendiente positiva.
-/
namespace Auditoria.Rutas
open CollatzPosDens.Level.FixedTime
noncomputable section

def Ley (C : ℕ → ℝ) : Prop := ∀ a b : ℕ, 0 < a →
    (4*a=b+1 ∨ 4*b=3*a+1 ∨ 2*b=3*a) → C a = C b
def Fila (C : ℕ → ℝ) (m r : ℕ) : Prop :=
  Casi (fun v => C (m*v+r)) (fun v => C (2*(m*v+r)))
def Hoja (C : ℕ → ℝ) (d a b : ℕ) : Prop :=
  Casi (fun v => C (a*v+b)) (fun v => C (2*(a*v+b)-d))

abbrev Afin := ℕ × ℕ
def ev (x : Afin) (v : ℕ) := x.1*v+x.2

def libre (x y : Afin) := decide (0 < x.2 ∧
  ((4*x.1=y.1 ∧ 4*x.2=y.2+1) ∨ (4*y.1=3*x.1 ∧ 4*y.2=3*x.2+1) ∨
   (2*y.1=3*x.1 ∧ 2*y.2=3*x.2)))
def consulta (m r : ℕ) (x y : Afin) := decide (0<x.1 ∧ 0<x.2 ∧ x.1%m=0 ∧ x.2%m=r ∧
   ((y.1=2*x.1 ∧ y.2=2*x.2) ∨ (y.1=3*x.1 ∧ y.2=3*x.2)))
def arista (m r : ℕ) (x y : Afin) :=
  libre x y || libre y x || consulta m r x y || consulta m r y x

def valido (m r : ℕ) (x z : Afin) : List Afin → Bool
  | [] => arista m r x z
  | y :: l => arista m r x y && valido m r y z l

variable {C : ℕ → ℝ} {m r d a b : ℕ} {x y z : Afin}

lemma libre_ok (hc : Ley C) (e : libre x y = true) :
    Casi (fun v => C (ev x v)) (fun v => C (ev y v)) := by
  simp only [libre,decide_eq_true_eq] at e
  apply Casi.exacta
  intro v
  apply hc _ _ (by unfold ev; omega)
  unfold ev
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  rcases e.2 with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · exact Or.inl (by rw [h]; omega)
  · exact Or.inr (.inl (by rw [h]; omega))
  · exact Or.inr (.inr (by rw [h,k]))

lemma consulta_ok (hc : Ley C) (_hm : 0 < m) (hs : Fila C m r)
    (e : consulta m r x y = true) :
    Casi (fun v => C (ev x v)) (fun v => C (ev y v)) := by
  simp only [consulta,decide_eq_true_eq] at e
  obtain ⟨u,v,g,h,t⟩ := e
  have h₁ : m*(x.1/m)=x.1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero g)
  have h₂ : m*(x.2/m)+r=x.2 := by rw [← h]; exact Nat.div_add_mod _ _
  have h₃ : 0 < x.1/m := by
    by_contra! hj
    rw [Nat.eq_zero_of_le_zero hj,mul_zero] at h₁
    omega
  have eq (n : ℕ) : m*(x.1/m*n+x.2/m)+r = ev x n := by
    rw [Nat.mul_add,← Nat.mul_assoc,h₁,Nat.add_assoc,h₂]
    rfl
  have hh := Casi.restricta hs h₃ (x.2/m)
  simp only [eq] at hh
  apply hh.cadena
  apply Casi.exacta
  intro n
  rcases t with ⟨ha,hb⟩|⟨ha,hb⟩
  · simp only [ev,ha,hb,Nat.mul_add,← Nat.mul_assoc]
  · apply hc
    · unfold ev; omega
    · right; right
      simp only [ev,ha,hb]
      ring

lemma arista_ok (hc : Ley C) (hm : 0 < m) (hs : Fila C m r)
    (e : arista m r x y = true) :
    Casi (fun v => C (ev x v)) (fun v => C (ev y v)) := by
  simp only [arista,Bool.or_eq_true] at e
  rcases e with ((e|e)|e)|e
  · exact libre_ok hc e
  · exact (libre_ok hc e).simetria
  · exact consulta_ok hc hm hs e
  · exact (consulta_ok hc hm hs e).simetria

lemma camino (hc : Ley C) (hm : 0 < m) (hs : Fila C m r) {l : List Afin}
    (e : valido m r x z l = true) :
    Casi (fun v => C (ev x v)) (fun v => C (ev z v)) := by
  induction l generalizing x with
  | nil => exact arista_ok hc hm hs e
  | cons y l ih =>
    simp only [valido,Bool.and_eq_true] at e
    exact (arista_ok hc hm hs e.1).cadena (ih e.2)

theorem cert (hc : Ley C) (hm : 0 < m) (hs : Fila C m r)
    (hd : d ≤ 2*b) (l : List Afin)
    (e : valido m r (a,b) (2*a,2*b-d) l = true) : Hoja C d a b := by
  have h := camino hc hm hs e
  have hz (v : ℕ) : ev (2*a,2*b-d) v = 2*(a*v+b)-d := by
    simp only [ev,Nat.mul_add,← Nat.mul_assoc]
    omega
  simp only [hz] at h
  exact h

theorem parte (l : Hoja C d (2*a) b) (r : Hoja C d (2*a) (b+a)) :
    Hoja C d a b := by
  unfold Hoja
  apply Casi.reunir (by decide : 0 < 2)
  intro i hi
  rcases (show i=0 ∨ i=1 by omega) with h|h
  · subst i
    simp only [Nat.add_zero,Nat.mul_left_comm a 2,←Nat.mul_assoc]
    simpa only [Hoja,Nat.mul_comm 2 a] using l
  · subst i
    have he (n : ℕ) : a*(2*n+1)+b = 2*a*n+(b+a) := by ring
    simp only [he]
    exact r

theorem tabla (hm : 0 < m) (t : ∀ b, 0 < b → b ≤ m → Hoja C d m b) :
    Casi (fun n => C (n+1)) (fun n => C (2*(n+1)-d)) := by
  apply Casi.reunir hm
  intro r hr
  simp only [Nat.add_assoc]
  exact t (r+1) (by omega) (by omega)

theorem hijas (par : Casi (fun n => C (n+1)) (fun n => C (2*(n+1)-0)))
    (impar : Casi (fun n => C (n+1)) (fun n => C (2*(n+1)-1))) :
    Casi (fun n => C (n+1)) (fun n => C (n/2+1)) := by
  apply Casi.reunir (by decide : 0 < 2)
  intro i hi
  rcases (show i=0 ∨ i=1 by omega) with h|h
  · subst i
    have he (n : ℕ) : 2*n+1=2*(n+1)-1 := by omega
    simp only [Nat.add_zero,Nat.mul_div_right _ (by decide : 0 < 2),he]
    exact impar.simetria
  · subst i
    have h₁ (n : ℕ) : (2*n+1)/2=n := by omega
    have h₂ (n : ℕ) : 2*n+1+1=2*(n+1)-0 := by omega
    simp only [h₁,h₂]
    exact par.simetria

def indices (f : ℕ → ℝ) (n : ℕ) : ℝ := f (2*n-1)

theorem pares {f : ℕ → ℝ} (e : ∀ n, f (tmap n) = f n) (n : ℕ) :
    f (2*n) = f n := by
  rw [← e (2*n)]
  congr 1
  simp [tmap]

theorem ley_indices {f : ℕ → ℝ} (e : ∀ n, f (tmap n) = f n) : Ley (indices f) := by
  have hi (n : ℕ) (hn : 0 < n) : indices f n = f (3*n-1) := by
    unfold indices
    rw [← e (2*n-1)]
    congr 1
    unfold tmap
    split <;> omega
  intro a b ha he
  rw [hi a ha]
  rcases he with t|t|t
  · rw [hi b (by omega),show 3*b-1=2*(2*(3*a-1)) by omega,pares e,pares e]
  · unfold indices
    rw [show 3*a-1=2*(2*b-1) by omega,pares e]
  · unfold indices
    rw [show 3*a-1=2*b-1 by omega]

#print axioms cert
#print axioms tabla
#print axioms hijas
#print axioms ley_indices
end
end Auditoria.Rutas
