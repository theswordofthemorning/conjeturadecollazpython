/- Contar las palabras que superan alguna vez una razón dada.
   El argumento es un reparto entero por los dos hijos del árbol. -/
import EsperaMarcas
namespace MaximoPrefijos
open Salidas PalabrasExcursion BarreraInferior SumaParidades TiempoTecho
variable {h x a b M k : Nat}

def bajo (a b i w : Nat) := decide (b*3^w<a*2^i)

theorem tope (B : Nat → Nat → Bool) (l i w : Nat) : arbol B l i w≤2^l := by
  induction l generalizing i w with
  | zero => rw [arbol]; split <;> omega
  | succ l ih =>
    have := ih (i+1) w
    have := ih (i+1) (w+1)
    rw [arbol,Nat.pow_succ]
    split <;> omega

theorem reparto (a b l i w : Nat) :
    a*2^i*(2^l-arbol (bajo a b) l i w)≤b*3^w*2^l := by
  induction l generalizing i w with
  | zero =>
    rw [arbol]
    by_cases v : bajo a b i w=true
    · simp [v]
    rw [if_neg v]
    simp [bajo] at v
    simpa using v
  | succ l ih =>
    rw [arbol]
    by_cases v : bajo a b i w=true
    · rw [if_pos v,Nat.pow_succ]
      have p := ih (i+1) w
      have q := ih (i+1) (w+1)
      have s := tope (bajo a b) l (i+1) w
      have t := tope (bajo a b) l (i+1) (w+1)
      rw [Nat.pow_succ 2,← Nat.mul_assoc a,Nat.mul_right_comm (a*2^i) 2] at p q
      rw [Nat.pow_succ 3,← Nat.mul_assoc b,Nat.mul_right_comm (b*3^w) 3] at q
      rw [show 2^l*2-(arbol (bajo a b) l (i+1) w+arbol (bajo a b) l (i+1) (w+1))=
        (2^l-arbol (bajo a b) l (i+1) w)+(2^l-arbol (bajo a b) l (i+1) (w+1)) by omega,
        Nat.mul_add,← Nat.mul_assoc (b*3^w)]
      omega
    rw [if_neg v,Nat.sub_zero]
    simp [bajo] at v
    exact Nat.mul_le_mul_right _ v

def cruza (a b h x : Nat) := 1-camino (bajo a b) h 0 0 x

theorem cantidad (a b h : Nat) :
    a*suma (cruza a b h) (2^h)≤b*2^h := by
  let f := camino (bajo a b) h 0 0
  have p : suma (cruza a b h) (2^h)+suma f (2^h)=2^h := by
    have t (i : Nat) : cruza a b h i+f i=1 := by
      unfold cruza f
      have := binario (bajo a b) h 0 0 i
      omega
    rw [← adicion]
    simp only [t,constante,Nat.mul_one]
  have v : suma f (2^h)=arbol (bajo a b) h 0 0 := by
    simpa [f] using total (bajo a b) h 0 0 0 1 (by decide)
  have r := reparto a b h 0 0
  have e : 2^h-suma f (2^h)=suma (cruza a b h) (2^h) := by omega
  simp only [Nat.pow_zero,Nat.mul_one,← v,e] at r
  exact r

theorem evento (u : x<2^h) (p : ∃ i, i≤h ∧ M<iterar i x) :
    cruza M (2*2^h) h x=1 := by
  obtain ⟨i,t,v⟩ := p
  have g := Nat.pow_le_pow_right (by decide : 0<2) t
  have s : M*2^i < 2*2^h*3^(cuenta i x) := by
    rw [Nat.mul_comm M,Nat.mul_comm (2*2^h)]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt v))
      (Nat.lt_of_lt_of_le (RetornoExcursion.final i x) (Nat.mul_le_mul_left _ (by omega)))
  have y : camino (bajo M (2*2^h)) h 0 0 x≠1 := by
    intro e
    have := criterio.mp e i t
    simp [bajo] at this
    omega
  unfold cruza
  have := binario (bajo M (2*2^h)) h 0 0 x
  omega

end MaximoPrefijos
#print axioms MaximoPrefijos.tope
#print axioms MaximoPrefijos.reparto
#print axioms MaximoPrefijos.cantidad
#print axioms MaximoPrefijos.evento
