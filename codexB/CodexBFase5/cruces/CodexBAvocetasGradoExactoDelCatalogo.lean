import CodexBAvocetasQuePesosDesaparecen

/- Codex B · R755 · Avocetas. Cada destino de peso máximo aporta la misma constante positiva. Los de peso menor no contribuyen a esa diferencia. -/
namespace CodexBAvocetasGradoExactoDelCatalogo
open Finset
open CodexBAvocetasDelBitAlTramo (bit)
open CodexBAvocetasLasFibrasDelCatalogo (lista total suma)
open CodexBAvocetasCuentaDeUnaFibra (cuenta)
open CodexBAvocetasCatalogoDeDestinos (entrada)
open CodexBAvocetasConteoDeLasExcepciones (grado)
open CodexBAvocetasPeriodoDeUnDestino (periodo)
open CodexBAvocetasDiferenciasDeUnConteo (delta dif)
open CodexBAvocetasQuePesosDesaparecen (capa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def cantidad (g M p q w : ℕ) := ((lista g M p q).filter fun a=>a.1=w).card
def orden (g M p q W j : ℕ) := delta (periodo W) (fun t=>total g M p q (t+1)) W j

variable {g M p q W : ℕ}

theorem hay (h : grado g M p q=W+1) : 0<cantidad g M p q (W+1) := by
  have l : (lista g M p q).Nonempty := by
    by_contra! e
    simp [grado,e] at h
  obtain ⟨a,u,r⟩ := exists_mem_eq_sup _ l Prod.fst
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨u,r.symm.trans h⟩⟩

theorem formula (u : bit g M p q=false) (h : grado g M p q=W+1) (j : ℕ) :
    orden g M p q (W+1) j=cantidad g M p q (W+1)*(periodo (W+1):ℤ)^W := by
  let S := lista g M p q
  let P := periodo (W+1)
  have t : (fun k=>(total g M p q (k+1):ℤ))=
      (fun k=>∑ a ∈ S,(cuenta k a.1 a.2:ℤ)) := by
    funext k
    rw [suma u,Nat.cast_sum]
  rw [orden,t,CodexBAvocetasDiferenciasDeUnConteo.suma S
    (fun a k=>(cuenta k a.1 a.2:ℤ))]
  have z : ∑ a ∈ S,(if a.1=W+1 then (P:ℤ)^W else 0)=cantidad g M p q (W+1)*(P:ℤ)^W := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    rfl
  apply Eq.trans _ z
  refine sum_congr rfl fun a e=>?_
  have b : a.1≤W+1 := (le_sup (f:=Prod.fst) e).trans_eq h
  have r := ((entrada g M p q a.1 a.2).mp (List.mem_toFinset.mp e)).2
  exact capa b j a.2 r.unidad

theorem positiva (u : bit g M p q=false) (h : grado g M p q=W+1) (j : ℕ) :
    0<orden g M p q (W+1) j := by
  rw [formula u h]
  have l := hay h
  unfold periodo
  positivity

end CodexBAvocetasGradoExactoDelCatalogo
#print axioms CodexBAvocetasGradoExactoDelCatalogo.hay
#print axioms CodexBAvocetasGradoExactoDelCatalogo.formula
#print axioms CodexBAvocetasGradoExactoDelCatalogo.positiva
