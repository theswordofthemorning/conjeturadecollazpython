import CodexBChoqueDiecisiete

/- Codex B · Ventana de 17. Control de las otras ramas alrededor del
   padre 31483 cuando el índice del padre es par. En esta prueba se
   conservan los dos posibles restos de cada padre a un bit más. -/
namespace CodexBPrueba31483
open Salidas (T iterar)
open Reinicios (peso)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {d x y j k h z : ℕ}

def A (n : ℕ) := 31483+1179648*n
def B (n : ℕ) := 983143+1179648*n
def M (w : ℕ) : ℕ := 3^(2+min 11 w)

def libre : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | d+1,z,h =>
    let q := T z
    let a := h+z%2
    decide (q%M a≠42553%M a) && libre d q a

def distinto : ℕ → ℕ → ℕ → Bool
  | 0,z,g => z%1594323 != g
  | d+1,z,g => z%1594323 != g && distinto d (T z) g

def controla (s : ℕ) :=
  let g := iterar 17 s%1594323
  libre 16 s 0 && distinto 16 31483 g && distinto 15 (T (A 52923)) g &&
    decide (g=42553 ∨ g=A 52923%1594323 → s=31483)

def ambos (r : ℕ) := controla r && controla (r+589824)

theorem libre_dato (p : libre d z h=true) (l : 0<j) (u : j≤d) :
    iterar j z%M (h+peso j z)≠42553%M (h+peso j z) := by
  induction d generalizing j z h with
  | zero => omega
  | succ d ih =>
    rw [libre,Bool.and_eq_true,decide_eq_true_eq] at p
    cases j with
    | zero => omega
    | succ j =>
      rw [iterar,peso,←add_assoc]
      cases j with
      | zero => simpa only [iterar,peso,add_zero] using p.1
      | succ j => exact ih p.2 (by omega) (by omega)

theorem distinto_dato (p : distinto d z x=true) (l : j≤d) :
    iterar j z%1594323≠x := by
  induction d generalizing j z with
  | zero =>
    rw [show j=0 by omega,iterar]
    simpa only [distinto,bne_iff_ne] using p
  | succ d ih =>
    rw [distinto,Bool.and_eq_true,bne_iff_ne] at p
    cases j with
    | zero => rw [iterar];exact p.1
    | succ j => rw [iterar];exact ih p.2 (by omega)

theorem datos (p : controla z=true) :
    (∀ j, 0<j → j≤16 → iterar j z%M (peso j z)≠42553%M (peso j z)) ∧
    (∀ j≤16, iterar j (A 0)%1594323≠iterar 17 z%1594323) ∧
    (∀ j, 0<j → j≤16 → iterar j (A 52923)%1594323≠iterar 17 z%1594323) ∧
    ((iterar 17 z%1594323=42553 ∨ iterar 17 z%1594323=A 52923%1594323) → z=31483) := by
  simp only [controla,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨⟨a,b⟩,c⟩,q⟩ := p
  refine ⟨fun _ l u=>by simpa only [zero_add] using libre_dato a l u,
    fun _ l=>distinto_dato b l,?_,q⟩
  rintro (_|j) l u
  · omega
  rw [iterar]
  exact distinto_dato c (by omega)

end CodexBPrueba31483
#print axioms CodexBPrueba31483.datos
