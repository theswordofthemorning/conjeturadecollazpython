import CodexBFranjasTernarias
import Lean.Elab.Tactic

/- Codex B · Tabla dispersa por intervalos. Cada hoja aporta un solo
   bit, sólo si el control f lo autoriza. El árbol y sus puntos de
   separación se pueden proponer sin ninguna hipótesis de orden. -/
namespace CodexBMapaDeBits
open CodexBFranjasTernarias

inductive Mapa (α : Type)
| hoja (dato : α)
| une (salto : ℕ) (izq der : Mapa α)
deriving Lean.ToExpr

variable {α : Type}
def punto (lo : ℕ) (i : Option ℕ) : ℕ :=
  match i with
  | none => 0
  | some j => if lo≤j then 1 <<< (j-lo) else 0

def pinta (f : α → Option ℕ) (lo : ℕ) : Mapa α → ℕ
| .hoja a => punto lo (f a)
| .une d u v => pinta f lo u ||| (pinta f (lo+d) v <<< d)

def arma (a : α) (pos : α → ℕ) : ℕ → ℕ → List α → Mapa α
| 0,_,xs => .hoja (xs.headD a)
| k+1,lo,xs =>
  let n := xs.length/2
  if n=0 then .hoja (xs.headD a) else
    let d := pos (xs[n]?.getD a)-lo
    .une d (arma a pos k lo (xs.take n)) (arma a pos k (lo+d) (xs.drop n))

def mapa (a : α) (pos : α → ℕ) (xs : List α) : Mapa α :=
  arma a pos 32 0 (xs.mergeSort (fun u v=>pos u≤pos v))

def cubreLista : List ℕ → ℕ
| [] => 0
| i::l => (1 <<< i) ||| cubreLista l

variable {i j x lo : ℕ} {f : α → Option ℕ} {m : Mapa α}

theorem vacio (h : (0:ℕ).testBit i=true) : False := by
  simp [Nat.testBit_eq_decide_div_mod_eq] at h

theorem uno_solo (h : (1:ℕ).testBit i=true) : i=0 := by
  have l := bit_uno.mp (show (uno 1).testBit i=true from h)
  omega

theorem unico (h : ((1:ℕ) <<< j).testBit i=true) : j = i := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  have := uno_solo h.2
  omega

theorem lee_lista {xs : List ℕ} (h : (cubreLista xs).testBit i=true) : i∈xs := by
  induction xs with
  | nil => exact (vacio h).elim
  | cons a xs ih =>
    rw [cubreLista,Nat.testBit_or,Bool.or_eq_true] at h
    exact List.mem_cons.mpr (h.imp (fun b=>(unico b).symm) ih)

theorem lee_punto {p : Option ℕ} (h : (punto lo p).testBit i=true) : p=some (lo+i) := by
  cases p with
  | none => exact (vacio h).elim
  | some j =>
    rw [punto] at h
    split at h
    · have := unico h
      congr 1
      omega
    exact (vacio h).elim

theorem lee (h : (pinta f lo m).testBit i=true) : ∃ a, f a=some (lo+i) := by
  induction m generalizing lo i with
  | hoja a => exact ⟨a,lee_punto h⟩
  | une d u v ih jh =>
    rw [pinta,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with b|⟨l,b⟩
    · exact ih b
    rw [show lo+i=lo+d+(i-d) by omega]
    exact jh b

theorem origen (h : (pinta f 0 m).testBit i=true) : ∃ a, f a=some i := by
  simpa only [zero_add] using lee h

end CodexBMapaDeBits
#print axioms CodexBMapaDeBits.lee_lista
#print axioms CodexBMapaDeBits.origen
