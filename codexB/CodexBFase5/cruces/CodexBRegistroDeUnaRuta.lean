import CodexBRutaConResiduo
import CodexBDatosPeriodicos

/- Codex B · Consultar todas las listas de una duración en cualquiera
   de los dos sentidos, junto con una observación del viajero extremo.
   En el orden inverso la lista se escribe en su dirección original. -/
namespace CodexBRegistroDeUnaRuta
open CodexBTextoDeUves CodexBVentanaDeRutas CodexBRutaConResiduo
open CodexBDatosPeriodicos CodexBPeriodicas
open scoped Classical
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
inductive Sentido where
| directo
| inverso
open Sentido
variable {x y z w m n : ℕ} {L K : List Pieza} {s : Sentido}
variable {α : Type} {f g : ℕ → α}

def recorre : Sentido → List Pieza → ℕ → ℕ → Prop
  | directo,L,x,y => lee L x y
  | inverso,L,x,y => lee L y x

def modulo : Sentido → ℕ → ℕ
  | directo,n => ancho n
  | inverso,n => alto n

def mira (s : Sentido) (n : ℕ) (f : ℕ → α) (x : ℕ) (L : List Pieza) (a : α) :=
  largo L=n ∧ ∃ y, recorre s L x y ∧ f y=a

theorem positivo (s : Sentido) (n : ℕ) : 0<modulo s n := by
  cases s <;> simp only [modulo,ancho,alto] <;> positivity

theorem inyecta (t : largo L=largo K) (a : recorre s L x y) (b : recorre s K z y) :
    x=z := by
  cases s with
  | directo => exact (CodexBExtremosUnicos.o_iguales_o_disjuntas t a b (.inr rfl)).1
  | inverso => exact (CodexBExtremosUnicos.o_iguales_o_disjuntas t a b (.inl rfl)).2.1

theorem alcance (a : recorre s L x y) : y ≤ 2^(14*largo L)*x := by
  cases s with
  | directo => exact tamano a
  | inverso =>
    have v := CodexBComponenteIlimitada.de_tiempo (CodexBRutaAbierta.abre a)
    exact (show y≤x by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem transporta (g : x ≡ z [MOD modulo s (largo L)*m]) (a : recorre s L x y) :
    ∃ w, recorre s L z w ∧ y ≡ w [MOD m] := by
  cases s with
  | directo => exact ida g a
  | inverso => exact vuelta g a

theorem conserva (p : Tabla m f) (g : x ≡ z [MOD modulo s n*m])
    (a : α) (h : mira s n f x L a) : mira s n f z L a := by
  obtain ⟨rfl,y,v,rfl⟩ := h
  obtain ⟨w,b,t⟩ := transporta g v
  exact ⟨rfl,w,b,(p t).symm⟩

theorem tabla (p : Tabla m f) (s : Sentido) (n : ℕ) :
    Tabla (modulo s n*m) (mira s n f) := by
  intro i j e
  funext L a
  exact propext ⟨conserva p e a,conserva p e.symm a⟩

theorem cambia (t : dif (mira s n f) (mira s n g) x) :
    ∃ L y, largo L=n ∧ recorre s L x y ∧ dif f g y := by
  by_contra! e
  apply t
  funext L a
  apply propext
  refine and_congr_right (fun b=>exists_congr (fun y=>and_congr_right (fun h=>?_)))
  have r : f y=g y := of_not_not (e L y b h)
  rw [r]

end CodexBRegistroDeUnaRuta

#print axioms CodexBRegistroDeUnaRuta.inyecta
#print axioms CodexBRegistroDeUnaRuta.alcance
#print axioms CodexBRegistroDeUnaRuta.tabla
#print axioms CodexBRegistroDeUnaRuta.cambia
