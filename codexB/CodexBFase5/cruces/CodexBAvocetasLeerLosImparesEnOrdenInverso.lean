import CodexBAvocetasElNumeroDeCopiasQuePermanecen

/- Codex B · R1218 · Avocetas. La palabra registra para cada paso impar cuántos pares lo precedieron. Se lee desde el último impar y se conserva el término aditivo exacto. -/
namespace CodexBAvocetasLeerLosImparesEnOrdenInverso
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

def pares (d i : ℕ) := d-peso d i

def orden : ℕ → List ℕ → Prop
| _,[] => True
| s,a::l => a≤s ∧ orden a l

def palabra : ℕ → ℕ → List ℕ
| 0,_ => []
| k+1,i => if iterar k i%2=0 then palabra k i else pares k i::palabra k i

def suma : List ℕ → ℕ
| [] => 0
| a::l => 2^(a+l.length)+3*suma l

theorem reduce (g : orden a l₁) (h : a≤b) : orden b l₁ := by
  cases l₁ with
  | nil => trivial
  | cons x l =>
    rw [orden] at g ⊢
    exact ⟨g.1.trans h,g.2⟩

theorem longitud (d i : ℕ) : (palabra d i).length=peso d i := by
  induction d with
  | zero => simp [palabra,peso]
  | succ d ih =>
    rw [palabra,partes]
    rcases Nat.mod_two_eq_zero_or_one (iterar d i) with p|p <;> simp [p,ih]

theorem ordenada (d i : ℕ) : orden (pares d i) (palabra d i) := by
  induction d with
  | zero => simp [palabra,orden]
  | succ d ih =>
    rw [palabra,pares,partes]
    rcases Nat.mod_two_eq_zero_or_one (iterar d i) with p|p
    · rw [p,ite_eq_left rfl]
      exact reduce ih (by unfold pares;omega)
    rw [p,ite_eq_right (by decide : (1:ℕ)≠0),orden]
    exact ⟨by unfold pares;omega,ih⟩

theorem constante (d i : ℕ) : suma (palabra d i)=extra d i := by
  induction d with
  | zero => simp [palabra,extra,suma]
  | succ d ih =>
    rw [palabra,extra]
    split
    · exact ih
    rw [suma,longitud,pares,Nat.sub_add_cancel (pocos d i),ih,add_comm]

theorem formula (f : Firma d i w y) : 2^d*y=3^w*i+suma (palabra d i) := by
  rw [constante,valor f]

end CodexBAvocetasLeerLosImparesEnOrdenInverso
#print axioms CodexBAvocetasLeerLosImparesEnOrdenInverso.reduce
#print axioms CodexBAvocetasLeerLosImparesEnOrdenInverso.longitud
#print axioms CodexBAvocetasLeerLosImparesEnOrdenInverso.ordenada
#print axioms CodexBAvocetasLeerLosImparesEnOrdenInverso.constante
#print axioms CodexBAvocetasLeerLosImparesEnOrdenInverso.formula
