import CodexBAvocetasNoBastanLosEstadosALosCuatroPasos

/- Codex B · R1211 · Avocetas. Antes de cada paso impar de una copia que resiste, la potencia de dos queda acotada por el mayor salto admisible con el peso previo. -/
namespace CodexBAvocetasElMayorSaltoEnCadaPeso
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

def avanza (M z : ℕ) := if z<3*M then 4*z else 2*z

def salto : ℕ → ℕ
| 0 => 2
| w+1 => avanza (3^w) (salto w)

def cargo : ℕ → ℕ
| 0 => 0
| w+1 => 3*cargo w+salto w

theorem tramo (w : ℕ) : 2*3^w≤salto w ∧ salto w<4*3^w := by
  induction w with
  | zero => decide
  | succ w ih =>
    rw [salto,avanza,pow_succ]
    split <;> omega

theorem diadico (w : ℕ) : ∃p, salto w=2^p := by
  induction w with
  | zero => exact ⟨1,rfl⟩
  | succ w ih =>
    obtain ⟨p,h⟩ := ih
    rw [salto,avanza,h]
    split
    · exact ⟨2+p,by rw [pow_add];rfl⟩
    exact ⟨1+p,by rw [pow_add,pow_one]⟩

theorem maximo (h : 2^k<4*3^w) : 2^k≤salto w := by
  have t := (tramo w).1
  obtain ⟨p,b⟩ := diadico w
  rw [b] at t ⊢
  by_cases g : k≤p
  · exact Nat.pow_le_pow_right (by decide) g
  have l := Nat.pow_le_pow_right (by decide : 0<2) (by omega : p+1≤k)
  rw [pow_succ] at l
  omega

theorem antes (u : i<2^d) (v : Resiste d i) (l : k≤d) :
    2^k≤salto (peso k i) := maximo (pesado u v l)

end CodexBAvocetasElMayorSaltoEnCadaPeso
#print axioms CodexBAvocetasElMayorSaltoEnCadaPeso.tramo
#print axioms CodexBAvocetasElMayorSaltoEnCadaPeso.diadico
#print axioms CodexBAvocetasElMayorSaltoEnCadaPeso.maximo
#print axioms CodexBAvocetasElMayorSaltoEnCadaPeso.antes
