import CodexBAvocetasHuecosDeUnaFamiliaFinita

/- Codex B · R1502 · Avocetas. Si los predicados que quedan al fijar los dígitos bajos forman una familia finita, hay una progresión que ningún prefijo alto puede ocupar. -/
namespace CodexBAvocetasLosRestosDeUnLectorFinito
open Salidas (T iterar sumar)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo anterior)
open CodexBAvocetasDosListasParaElMismoDestino (conPlazo libres con sin menos)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasElCosteDeRetirarElPlazo (factor densidad superan)
open CodexBAvocetasInfinitosGanadoresAunSinPlazo (sin_techo)
open CodexBPasoTernario (ajusta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso (socio)
open CodexBAvocetasPrepararUnaProgresionDeRivales (separa fija unidad)
open CodexBAvocetasUnaSubprogresionConLaMismaDivisibilidad (ajustada)
open CodexBAvocetasUnaSubprogresionEnteraPierde (Huecos rivales huecos)
variable {f₀ g₀ : ℕ → Prop} {R₀ : Finset (ℕ → Prop)}
open CodexBAvocetasHuecosDeUnaFamiliaFinita (hereda compone comun)

def Finito (b : ℕ) (F : ℕ → Prop) :=
  ∃R : Finset (ℕ → Prop),∀k r,r<b^k → (fun q=>F (b^k*q+r))∈R

def Puede (b : ℕ) (F : ℕ → Prop) (x : ℕ) :=
  ∃k r,r<b^k ∧ F (b^k*x+r)

theorem propio (b : ℕ) (a : f₀ n) : Puede b f₀ n := ⟨0,0,by simp,by simpa⟩

theorem baja (l : r<b^m) (h : Puede b f₀ (b^m*x+r)) : Puede b f₀ x := by
  obtain ⟨k,s,p,t⟩ := h
  refine ⟨k+m,b^k*r+s,?_,?_⟩
  · rw [pow_add]
    exact (Nat.add_lt_add_left p _).trans_le
      (by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ l)
  rwa [pow_add,mul_assoc,←add_assoc,←mul_add]

theorem hueco (p : 0<b) (a : Finito b f₀) (h : Huecos f₀) :
    ∃A>0,∃B,∀n,¬Puede b f₀ (A*n+B) := by
  classical
  obtain ⟨R,t⟩ := a
  obtain ⟨A,q,B,u⟩ := comun (R₀:=R.filter Huecos) (fun _ w=>(mem_filter.mp w).2)
  refine ⟨A,q,B,?_⟩
  rintro n ⟨k,r,l,v⟩
  exact u _ (mem_filter.mpr ⟨t k r l,compone h (by positivity) r⟩) n v

end CodexBAvocetasLosRestosDeUnLectorFinito
#print axioms CodexBAvocetasLosRestosDeUnLectorFinito.propio
#print axioms CodexBAvocetasLosRestosDeUnLectorFinito.baja
#print axioms CodexBAvocetasLosRestosDeUnLectorFinito.hueco
