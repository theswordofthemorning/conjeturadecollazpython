import CodexBDosCopias

/- Codex B · Verificador inverso. Busca toda V que llegue al sitio
   prescrito y comprueba por separado la V siguiente. -/
namespace CodexBExcluyeCopias
open Salidas Reinicios CodexBTrazo CodexBPosicion CodexBVRepetidas CodexBDosCopias
variable {D W z d w y i n : ℕ}

def final (D W z x : ℕ) : Bool :=
  decide (x%6=4) && decide (Trazo D W (x+6) z)

def hay (D W z : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,w,y=>decide (w=0) && final D W z y
  | d+1,w,y=>
    if w=0 then final D W z (2^(d+1)*y)
    else if d+1<w ∨ y%3=0 then false
    else hay D W z d w (2*y) ||
      (decide (y%3=2) && hay D W z d (w-1) ((2*y-1)/3))

theorem ultimo (g : Trazo D W (V (i+1)) z) : final D W z (V i)=true := by
  have e : V i%6=4 := by unfold V;omega
  simp [final,e,show V i+6=V (i+1) by unfold V;omega,g]

theorem completo (g : Trazo d w (V i) y) (s : Trazo D W (V (i+1)) z) :
    hay D W z d w y=true := by
  induction d generalizing y w with
  | zero =>
    simp only [Trazo,iterar,peso] at g
    rw [hay,←g.1,←g.2]
    exact Bool.and_eq_true_iff.mpr ⟨by decide,ultimo s⟩
  | succ d ih =>
    rw [hay]
    by_cases p : w=0
    · subst w
      rw [ite_eq_left rfl,← (nulo _).mp g]
      exact ultimo s
    have j := unidad g (by omega)
    have l : w≤d+1 := g.2 ▸ CodexBTrazo.cota _ _
    rw [ite_eq_right p,ite_eq_right (show ¬(d+1<w ∨ y%3=0) by omega)]
    have a := g.1
    have b := g.2
    rw [sumar] at a
    rw [Cota.sumaPeso] at b
    let x := iterar d (V i)
    change T x=y at a
    change peso d (V i)+(x%2+0)=w at b
    unfold T at a
    rw [Bool.or_eq_true]
    split at a
    · left
      exact ih ⟨show x=2*y by omega,by omega⟩
    · right
      have k : y%3=2 := by omega
      have t : Trazo d (w-1) (V i) ((2*y-1)/3) := ⟨show x=(2*y-1)/3 by omega,by omega⟩
      simp [k,ih t]

theorem excluye (e : hay D w (V n) D w (V n)=false) : ¬Dos D w := by
  intro h
  obtain ⟨i,a,b⟩ := h n
  have := completo a b
  rw [e] at this
  contradiction

theorem tope (h : Dos D w) : w≤D := by
  obtain ⟨i,g,_⟩ := h 0
  rw [← g.2]
  exact CodexBTrazo.cota _ _

end CodexBExcluyeCopias
#print axioms CodexBExcluyeCopias.completo
#print axioms CodexBExcluyeCopias.excluye
