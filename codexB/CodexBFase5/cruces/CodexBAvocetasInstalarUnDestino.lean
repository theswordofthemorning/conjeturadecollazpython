import CodexBAvocetasNingunaParejaEscalada

/- Codex B · R713 · Avocetas. Todo destino elevado y admisible de la fecha j se coloca simultáneamente en tantas columnas V consecutivas como se desee, a profundidad j más g. -/
namespace CodexBAvocetasInstalarUnDestino
open CodexBAvocetasFilaDeUves (V)
open CodexBUnaFranjaParaTodosLosPrefijos (franjas Franja)
open CodexBDosPrefijosEnCualquierProgresion (recorta)
open CodexBTrazo (Trazo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def ancho (g w : ℕ) := 2^g*18*3^w

variable {y w g j t L : ℕ}

theorem encaja (l : y<ancho g w) (f : Franja j w (y%3^w) (8+18*(L+1)) t) :
    ∃ i, 0 < i ∧ i+L<2^(j+g) ∧ ∀ a≤L, Trazo j w (V (i+a)) y := by
  let r := y/3^w
  have u : r<2^g*18 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr l
  have v := f.2.1
  have b : 2^j*r+t+(8+18*(L+1))<18*2^(j+g) := by
    have s := Nat.mul_le_mul_left (2^j) (show r+1≤2^g*18 from u)
    rw [Nat.mul_succ,←mul_assoc,←pow_add] at s
    omega
  obtain ⟨i,p,_,q⟩ := recorta (d:=18*2^(j+g)) (m:=18) (a:=8) (t:=2^j*r+t) (L:=L)
    (by decide) (b.trans Nat.lt_two_pow_self)
  refine ⟨i,p,?_,fun a h=>?_⟩
  · obtain ⟨k,z,e⟩ := q L le_rfl
    omega
  obtain ⟨k,z,e⟩ := q a h
  have s := f.2.2 k z r
  rw [←add_assoc,e.symm,add_comm (3^w*r),Nat.mod_add_div] at s
  exact s

theorem instala (L : ℕ) :
    ∃ W, ∀ w≥W, ∃ H, ∀ j≥H, ∀ g y, y%3≠0 → y<ancho g w →
      ∃ i, 0 < i ∧ i+L<2^(j+g) ∧ ∀ a≤L, Trazo j w (V (i+a)) y := by
  obtain ⟨W,f⟩ := franjas (8+18*(L+1))
  refine ⟨W+1,fun w b=>?_⟩
  obtain ⟨H,u⟩ := f w (by omega)
  refine ⟨H,fun j h g y m l=>?_⟩
  have r : (y%3^w)%3≠0 := by rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : w≠0))]
  obtain ⟨t,s⟩ := u j h _ r (Nat.mod_lt _ (by positivity))
  exact encaja l s

end CodexBAvocetasInstalarUnDestino
#print axioms CodexBAvocetasInstalarUnDestino.encaja
#print axioms CodexBAvocetasInstalarUnDestino.instala
