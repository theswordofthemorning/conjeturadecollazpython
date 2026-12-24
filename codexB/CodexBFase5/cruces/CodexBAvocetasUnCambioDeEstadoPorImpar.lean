import CodexBAvocetasLeerLosImparesEnOrdenInverso

/- Codex B · R1219 · Avocetas. Dos palabras se comparan con una división exacta por tres en cada letra. Si una división falla se rechaza la comparación. -/
namespace CodexBAvocetasUnCambioDeEstadoPorImpar
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaVentanaDeLasCopias (valor)
open CodexBAvocetasElNumeroDeCopiasQuePermanecen (copias)
variable {l₁ l₂ l₃ : List ℕ} {c₀ c₁ c₂ c₃ : ℤ}
open CodexBAvocetasLeerLosImparesEnOrdenInverso (pares orden palabra suma reduce longitud ordenada constante formula)

def cambio (a b : ℕ) (c : ℤ) := 2*c+2^a-2^b

def lee : List ℕ → List ℕ → ℤ → Option ℤ
| [],[],c => some c
| a::l,b::r,c =>
    if cambio a b c%3=0 then lee l r (cambio a b c/3) else none
| _,_,_ => none

def balance (l r : List ℕ) (c z : ℤ) :=
    (2:ℤ)^l.length*c+suma l=3^l.length*z+suma r

theorem quita (h : (2:ℤ)^k*c₀%3=0) : c₀%3=0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,mul_right_comm] at h
    exact ih (by omega)

theorem paso (h : l₁.length=l₂.length) (a b : ℕ) :
    balance (a::l₁) (b::l₂) c₀ c₁ ↔
      (2:ℤ)^l₁.length*cambio a b c₀ + 3*suma l₁ =
        3*(3^l₁.length*c₁+suma l₂) := by
  unfold balance cambio
  rw [List.length_cons,suma,suma,←h]
  push_cast
  rw [pow_succ,pow_succ,pow_add,pow_add]
  constructor <;> intro g <;> linear_combination g

theorem divide (h : l₁.length=l₂.length) (a b : ℕ) :
    balance (a::l₁) (b::l₂) c₀ c₁ ↔
    cambio a b c₀%3=0 ∧ balance l₁ l₂ (cambio a b c₀/3) c₁ := by
  rw [paso h]
  constructor
  · intro e
    have m := quita (k:=l₁.length) (c₀:=cambio a b c₀) (by omega)
    refine ⟨m,?_⟩
    unfold balance
    have b : 3*(cambio a b c₀/3)=cambio a b c₀ := by omega
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination e + (2:ℤ)^l₁.length*b
  rintro ⟨m,f⟩
  unfold balance at f
  have t : 3*(cambio a b c₀/3)=cambio a b c₀ := by omega
  linear_combination 3*f - (2:ℤ)^l₁.length*t

theorem lectura (h : l₁.length=l₂.length) :
    lee l₁ l₂ c₀=some c₁ ↔ balance l₁ l₂ c₀ c₁ := by
  induction l₁ generalizing l₂ c₀ with
  | nil =>
    cases l₂ <;> simp_all [lee,balance,suma]
  | cons a l ih =>
    cases l₂ with
    | nil => simp at h
    | cons b r =>
      have f : l.length=r.length := by simpa using h
      rw [lee,divide f]
      split <;> simp_all [ih f]

end CodexBAvocetasUnCambioDeEstadoPorImpar
#print axioms CodexBAvocetasUnCambioDeEstadoPorImpar.quita
#print axioms CodexBAvocetasUnCambioDeEstadoPorImpar.paso
#print axioms CodexBAvocetasUnCambioDeEstadoPorImpar.divide
#print axioms CodexBAvocetasUnCambioDeEstadoPorImpar.lectura
