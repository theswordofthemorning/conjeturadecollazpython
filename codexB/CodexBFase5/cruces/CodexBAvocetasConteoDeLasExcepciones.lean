import CodexBAvocetasLasFibrasDelCatalogo

/- Codex B · R745 · Avocetas. El máximo peso de la lista da un grado y un período. Bastan los primeros (W+1) períodos para conocer exactamente todas las fechas positivas. -/
namespace CodexBAvocetasConteoDeLasExcepciones
open Finset
open CodexBAvocetasDelBitAlTramo (bit)
open CodexBAvocetasUnBloqueDecide (pesoMinimo)
open CodexBAvocetasCatalogoDeDestinos (entrada)
open CodexBAvocetasLasFibrasDelCatalogo
open CodexBAvocetasPeriodoDeUnDestino (periodo)
open CodexBAvocetasSumasDeBinomiales (Newton)
open CodexBAvocetasDeterminarElConteo (sube familia unica)
open CodexBAvocetasCadaPesoEsUnCuasipolinomio (ley)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def grado (g M p q : ℕ) := (lista g M p q).sup Prod.fst

variable {g M p q W : ℕ}

theorem cota (g M p q : ℕ) : grado g M p q<pesoMinimo g M := by
  have a : 0<pesoMinimo g M := by
    unfold pesoMinimo CodexBAvocetasRestosDeUnaRecta.comienzo
    omega
  unfold grado
  refine (Finset.sup_lt_iff a).mpr ?_
  rintro ⟨w,y⟩ e
  exact ((entrada ..).mp (List.mem_toFinset.mp e)).1

theorem ley_total (u : bit g M p q=false) (h : grado g M p q≤W) (r : ℕ) :
    Newton W (fun t=>total g M p q (r+t*periodo W+1)) := by
  simp only [suma u]
  refine familia (d:=W) (lista g M p q) (fun b t=>CodexBAvocetasCuentaDeUnaFibra.cuenta
    (r+t*periodo W) b.1 b.2) ?_
  intro b v
  have l : b.1≤W := (Finset.le_sup (f:=Prod.fst) v).trans h
  exact sube l (ley l r b.2)

theorem predice (u : bit g M p q=false) (h : grado g M p q≤W) (F : ℕ → ℕ)
    (f : ∀ r<periodo W, Newton W (fun t=>F (r+t*periodo W+1)))
    (e : ∀ j, 0<j → j≤(W+1)*periodo W → total g M p q j=F j) :
    ∀ j, 0<j → total g M p q j=F j := by
  rintro (_|j) l
  · omega
  have a : 0<periodo W := by unfold periodo;positivity
  have b := Nat.mod_lt j a
  have z := unica (ley_total u h (j%periodo W)) (f _ b) (by
    intro t m
    apply e _ (by omega)
    have := Nat.mul_le_mul_right (periodo W) m
    rw [Nat.succ_mul]
    omega)
  have d := congrFun z (j/periodo W)
  simpa only [mul_comm (j/periodo W),Nat.mod_add_div] using d

end CodexBAvocetasConteoDeLasExcepciones
#print axioms CodexBAvocetasConteoDeLasExcepciones.cota
#print axioms CodexBAvocetasConteoDeLasExcepciones.ley_total
#print axioms CodexBAvocetasConteoDeLasExcepciones.predice
