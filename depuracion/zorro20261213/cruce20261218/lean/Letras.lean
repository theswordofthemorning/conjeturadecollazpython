import PrecioLateral
import Cota

/-!
  Ratón y Leonas. El signo puede esperar una racha arbitraria de impares.
  La biyección conserva el signo terminal como dato de entrada. No se
  identifica una palabra codificada con la misma palabra de paridades.
-/
namespace Letras
open Salidas Reinicios PrecioLateral

/-- a=true representa el resto 1 y a=false el 2. -/
def marca (x : Nat) : Bool := x%3 == 1
def bit (x : Nat) : Bool := x%2 == 1
def mueve (a p : Bool) := !a && !p
def fisico (a s b : Bool) := if a then s else b
def proximo (a s b : Bool) := if a then b else s

def codifica (a : Bool) : List Bool → Bool → Bool × List Bool
  | [], t => (t,[])
  | p::l, t =>
    let (z,resto) := codifica (mueve a p) l t
    (fisico a p z, proximo a p z :: resto)

def descifra (a s : Bool) : List Bool → List Bool × Bool
  | [] => ([],s)
  | b::l =>
    let p := fisico a s b
    let (resto,t) := descifra (mueve a p) (proximo a s b) l
    (p::resto,t)

theorem recupera (a : Bool) (l : List Bool) (t : Bool) :
    descifra a (codifica a l t).1 (codifica a l t).2 = (l,t) := by
  induction l generalizing a with
  | nil => rfl
  | cons p l ih =>
    cases a <;> simp only [codifica,descifra,fisico,proximo,Bool.false_eq_true,
      ↓reduceIte, ih]

theorem vuelve (a s : Bool) (l : List Bool) :
    codifica a (descifra a s l).1 (descifra a s l).2 = (s,l) := by
  induction l generalizing a s with
  | nil => rfl
  | cons b l ih =>
    cases a <;> simp only [codifica,descifra,fisico,proximo,Bool.false_eq_true,
      ↓reduceIte, ih]

theorem largo (a s : Bool) (l : List Bool) : (descifra a s l).1.length = l.length := by
  induction l generalizing a s with
  | nil => rfl
  | cons b l ih => simp [descifra,ih]

def unos : List Bool → Nat
  | [] => 0
  | b::l => b.toNat + unos l

theorem balanza (a s : Bool) (l : List Bool) :
    unos (descifra a s l).1 + (descifra a s l).2.toNat = s.toNat + unos l := by
  induction l generalizing a s with
  | nil => simp [descifra,unos]
  | cons b l ih =>
    simp only [descifra, unos, Nat.add_assoc, ih]
    cases a <;> simp [fisico,proximo,Nat.add_left_comm]

theorem unidad {x : Nat} (h : x%3≠0) : T x%3 ≠ 0 ∧ marca (T x) = mueve (marca x) (bit x) := by
  rcases show x%3=1 ∨ x%3=2 by omega with a|a <;>
    rcases Nat.mod_two_eq_zero_or_one x with b|b <;>
      simp [T,marca,mueve,bit,a,b] <;> omega

theorem paridad (x : Nat) : (bit x).toNat = x%2 := by
  unfold bit
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> rfl

theorem comoBit {t : Nat} (r : t ≤ 1) : (t == 1).toNat = t := by
  rcases show t=0 ∨ t=1 by omega with rfl|rfl <;> rfl

theorem convertir {x s t : Nat} (e : Elige x s) (f : Elige (T x) t) :
    s = (fisico (marca x) (bit x) (t == 1)).toNat := by
  cases e with
  | decide x h => simp [fisico,marca,h,paridad]
  | sigue x s h g =>
    have a := unico f g
    simp only [fisico,marca,h,show (2 == (1:Nat))=false by rfl, Bool.false_eq_true,↓reduceIte]
    exact a.symm.trans (comoBit (indice f)).symm

theorem ajuste {x s t : Nat} (e : Elige x s) (f : Elige (T x) t) :
    x%2 + t = s + (proximo (marca x) (bit x) (t == 1)).toNat := by
  have r := indice f
  have a := comoBit r
  rw [convertir e f, ←paridad]
  cases marca x <;> simp [fisico,proximo,a,Nat.add_comm]

def palabra : Nat → Nat → List Bool
  | 0,_ => []
  | h+1,x => bit x :: palabra h (T x)

theorem peso_palabra (x h : Nat) : unos (palabra h x) = peso h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => simp [palabra,unos,peso,paridad,ih]

theorem signo {x h t : Nat} (hx : x%3≠0) (he : Elige (iterar h x) t) :
    Elige x (codifica (marca x) (palabra h x) (t == 1)).1.toNat := by
  induction h generalizing x with
  | zero =>
    have r := indice he
    change Elige x (t == 1).toNat
    rw [comoBit r]
    exact he
  | succ h ih =>
    obtain ⟨u,a⟩ := unidad hx
    have l := ih u he
    rw [palabra,codifica,←a]
    by_cases b : x%3=1
    · simp only [fisico,marca,b,beq_self_eq_true,↓reduceIte,paridad]
      exact Elige.decide x b
    have c : marca x = false := by simp [marca,b]
    simp only [c,fisico,Bool.false_eq_true,↓reduceIte]
    exact Elige.sigue x _ (by omega) l

#print axioms recupera
#print axioms vuelve
#print axioms largo
#print axioms balanza
#print axioms unidad
#print axioms convertir
#print axioms peso_palabra
#print axioms ajuste
#print axioms signo
end Letras
