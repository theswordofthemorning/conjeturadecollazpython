import UltimaCapa

/-!
  D y L pueden fijarse o cambiarse arbitrariamente de una escala a otra
  dentro de los límites. Se incluye un ejemplo creciente en ambos ejes.
-/
namespace CapasAltas
open Finset Filter Topology CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open Auditoria Auditoria.Arbol Fuse Fuse.Linear TresPistas
open scoped Classical
noncomputable section
variable {m u h k n a b j D x : ℕ} {F : ℕ → Prop} {p q : Pt} {s : SetP} {δ : ℝ}
local notation "ℓ" => Ritmo.rango
variable {L : ℕ}
def fase (u : ℕ) := Listas.escala (ℓ u)

structure Tabla where
  D : ℕ → ℕ
  L : ℕ → ℕ
  positiva : ∀ h, 0<L h
  pocos : ∀ h, D h < 2^h
  ancho : ∀ h, L h*3^D h ≤ 2^(2^h)
  uno_mas : ∀ h, 0<h → L h*3^(D h+1) ≤ 2^(2^h)

def alto (h : ℕ) : ℕ := 2^h/4-1

def amplia : Tabla where
  D h := alto h
  L h := 3^alto h
  positiva _ := by positivity
  pocos h := by have := Nat.lt_two_pow_self (n:=h); unfold alto; omega
  ancho h := by
    rw [←pow_add]
    have hi : 2*(alto h+alto h) ≤ 2^h := by have := Nat.lt_two_pow_self (n:=h); unfold alto; omega
    refine le_trans (Nat.pow_le_pow_left (by decide : 3≤2^2) _) ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  uno_mas h hh := by
    have he : 2 ≤ 2^h := by have := Nat.lt_two_pow_self (n:=h); omega
    rw [←pow_add]
    refine le_trans (Nat.pow_le_pow_left (by decide : 3≤2^2) _) ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold alto; omega)

def cabe (h D L : ℕ) := 0<L ∧ D<2^h ∧ L*3^(D+1) ≤ 2^(2^h)

def ajusta (d l : ℕ → ℕ) : Tabla where
  D h := if cabe h (d h) (l h) then d h else 0
  L h := if cabe h (d h) (l h) then l h else 1
  positiva h := by split;exact (by assumption : cabe h (d h) (l h)).1;exact zero_lt_one
  pocos h := by split;exact (by assumption : cabe h (d h) (l h)).2.1;positivity
  ancho h := by
    split
    · rename_i he
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))).trans he.2.2
    simp only [pow_zero,one_mul]
    exact Nat.one_le_pow _ _ (by decide)
  uno_mas h hh := by
    split
    · rename_i he
      exact he.2.2
    exact (by decide : 1*3^(0+1) ≤ 2^2).trans (Nat.pow_le_pow_right (by decide)
      ((show 2≤h+1 by omega).trans Nat.lt_two_pow_self))

variable (R : Tabla)

def altura (u : ℕ) := R.D (fase u)
def largo (u : ℕ) := R.L (fase u)
def bloque (u : ℕ) (p : Pt) := Dentro (altura R u) (largo R u) p
def vale (F : ℕ → Prop) (u : ℕ) := ∀ p, bloque R u p → F (lift p u)

theorem base (u : ℕ) : bloque R u (0,0) := en_cero (R.positiva _) _

theorem inicial (u : ℕ) (hv : vale R F u) : F u := by
  simpa only [levanta,add_zero] using hv _ (base R u)

theorem quedan (hp : bloque R u p) : p ∈ Escalas.lista u :=
  controla (R.pocos _).le (R.ancho _) hp

theorem entran (he : 0<fase u) (hj : sale (altura R u) (largo R u) j) :
    punta (altura R u) j ∈ Escalas.lista u :=
  controla (R.pocos _) (R.uno_mas _ he) (afuera hj)

theorem tolera (p : Pt) (hp : p ∈ Escalas.lista u) : p ∈ paleta (ℓ u) := by
  have hn : Listas.tam (ℓ u) ≤ ancho (ℓ u) := by unfold ancho;omega
  obtain ⟨h1,h2⟩ := Listas.miembro.mp hp
  exact Listas.miembro.mpr ⟨h1.trans hn,h2.trans_le (Nat.pow_le_pow_right (by decide) hn)⟩

theorem conserva (hf : After m F) (hp : Ceiling.CommonDensity F δ) :
    Tendsto (fun n : ℕ => acum (luz (vale R F)) n / n) atTop (𝓝 δ) := by
  refine extiende hf hp (fun u => inicial R u) ?_
  intro u hu hv
  unfold vale at hv
  push Not at hv
  obtain ⟨p,hp,he⟩ := hv
  exact ⟨p,tolera p (quedan R hp),fun h => he (h.mp hu)⟩

end
#print axioms amplia
#print axioms ajusta
#print axioms quedan
#print axioms entran
#print axioms conserva
end CapasAltas
