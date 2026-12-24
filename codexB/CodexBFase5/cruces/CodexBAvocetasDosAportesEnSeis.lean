import CodexBAvocetasDiferenciasDeUnConteo

/- Codex B · R752 · Avocetas. En seis fechas, dos posiciones del último impar dejan otra unidad ternaria para continuar. Esto calcula exactamente el crecimiento de la diferencia superior. -/
namespace CodexBAvocetasDosAportesEnSeis
open CodexBAvocetasDiferenciasDeUnConteo
open CodexBAvocetasPeriodoDeUnDestino (periodo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def punto (y : ℕ) := if y%3=2 ∧ ((2*y-1)/3)%3≠0 then 1 else 0

theorem resto (y : ℕ) : punto y=punto (y%9) := by
  unfold punto
  split_ifs <;> omega

theorem tabla : ∀ y<9, punto y+punto (2*y)+punto (4*y)+punto (8*y)+
    punto (16*y)+punto (32*y)=(if y%3=0 then 0 else 2) := by decide +kernel

theorem seis (y : ℕ) : punto y+punto (2*y)+punto (4*y)+punto (8*y)+
    punto (16*y)+punto (32*y)=(if y%3=0 then 0 else 2) := by
  have e (a : ℕ) : punto (a*y)=punto (a*(y%9)) := by
    rw [resto,resto (a*(y%9)),Nat.mul_mod_mod]
  rw [resto y,e,e,e,e,e,tabla _ (Nat.mod_lt _ (by decide)),
    Nat.mod_mod_of_dvd _ (by decide : 3∣9)]

variable {P k w : ℕ} {A : ℤ}

theorem aporta (u : ∀ j y, dif P k w j y=factor y A) (j y : ℕ) :
    dif P k (w+1) (j+1) y=dif P k (w+1) j (2*y)+punto y*A := by
  rw [recurre,u]
  by_cases h : y%3=2
  · by_cases b : ((2*y-1)/3)%3=0 <;> simp [punto,factor,h,b]
  simp [punto,h]

theorem bloque (u : ∀ j y, dif P k w j y=factor y A) (j y : ℕ) :
    dif P k (w+1) (j+6) y=dif P k (w+1) j (2^6*y)+factor y (2*A) := by
  rw [aporta u,aporta u,aporta u,aporta u,aporta u,aporta u]
  norm_num only [←mul_assoc, Nat.reducePow, Nat.reduceMul]
  have h := congrArg (fun x:ℕ=>(x:ℤ)) (seis y)
  simp only [Nat.cast_add] at h
  unfold factor
  split <;> simp_all only [ite_true,ite_false,Nat.cast_zero,Nat.cast_ofNat] <;>
    linear_combination A*h

end CodexBAvocetasDosAportesEnSeis
#print axioms CodexBAvocetasDosAportesEnSeis.resto
#print axioms CodexBAvocetasDosAportesEnSeis.tabla
#print axioms CodexBAvocetasDosAportesEnSeis.seis
#print axioms CodexBAvocetasDosAportesEnSeis.aporta
#print axioms CodexBAvocetasDosAportesEnSeis.bloque
