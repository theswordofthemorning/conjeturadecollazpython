import CodexBAvocetasSiempreNuevas

/- Codex B · R684 · Avocetas. El mapa de signo menos tiene su propia ley de levantamiento. La cuenta de impares se conserva al añadir bits por la izquierda. -/
namespace CodexBAvocetasLevantarElReflejo
open CodexBAvocetasReflejo (menos retro)
open CodexBAvocetasPesoReflejado (cuenta)
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta

theorem partir (d k x : ℕ) :
    retro (d+k) x=retro k (retro d x) ∧
    cuenta (d+k) x=cuenta d x+cuenta k (retro d x) := by
  induction d generalizing x with
  | zero => simp [retro,cuenta]
  | succ d ih =>
    rw [Nat.succ_add,retro,cuenta,retro,cuenta,(ih _).1,(ih _).2,add_assoc]
    exact ⟨rfl,rfl⟩

theorem mitad (x r : ℕ) :
    menos (x+2*r)=menos x+3^(x%2)*r := by
  unfold menos
  have a : (x+2*r)%2=x%2 := by omega
  rw [a]
  split
  next t => rw [t,pow_zero];omega
  next t => rw [show x%2=1 by omega,pow_one];omega

theorem alzar (d x b : ℕ) :
    retro d (x+2^d*b)=retro d x+3^cuenta d x*b ∧
    cuenta d (x+2^d*b)=cuenta d x := by
  induction d generalizing x b with
  | zero => simp [retro,cuenta]
  | succ d ih =>
    rw [pow_succ',mul_assoc,retro,cuenta,cuenta,mitad,show (x+2*(2^d*b))%2=x%2 by omega,
      mul_left_comm (3^(x%2)),(ih ..).1,(ih ..).2,retro,pow_add]
    exact ⟨by ring,rfl⟩

def Nivel (h y : ℕ) := y%3≠0 ∧ retro h y≠1 ∧ retro (h+1) y=1

theorem desplaza {h y z d : ℕ} (g : Nivel h y) (u : z%3≠0) (t : retro d z=y) :
    Nivel (d+h) z := by
  rw [Nivel,add_assoc,(partir d h z).1,(partir d (h+1) z).1,t]
  exact ⟨u,g.2⟩

end CodexBAvocetasLevantarElReflejo
#print axioms CodexBAvocetasLevantarElReflejo.partir
#print axioms CodexBAvocetasLevantarElReflejo.mitad
#print axioms CodexBAvocetasLevantarElReflejo.alzar
#print axioms CodexBAvocetasLevantarElReflejo.desplaza
