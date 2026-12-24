import CodexBAvocetasMuchasEnCadaFecha

/- Codex B · R748 · Avocetas. Cada par de la lista admite a lo sumo un origen por palabra binaria. Se obtiene una cota polinómica sin calcular los coeficientes. -/
namespace CodexBAvocetasPocasEnCadaFecha
open Finset
open CodexBAvocetasDelBitAlTramo (bit)
open CodexBAvocetasCuentaDeUnaFibra (cuenta inicial)
open CodexBAvocetasDosSumandos (dos ceros)
open CodexBAvocetasLasFibrasDelCatalogo (lista total suma)
open CodexBAvocetasConteoDeLasExcepciones (grado)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {g M p q : ℕ}

theorem palabras (j w y : ℕ) : cuenta j w y≤j.choose w := by
  induction j generalizing w y with
  | zero =>
    rw [inicial]
    split
    next e => rw [e.2,Nat.choose_zero_right]
    omega
  | succ j ih =>
    cases w with
    | zero => rw [ceros,Nat.choose_zero_right];split <;> omega
    | succ w =>
      rw [dos,Nat.choose_succ_succ,add_comm (j.choose w)]
      refine Nat.add_le_add (ih _ _) ?_
      split
      · exact ih _ _
      omega

theorem pocas (u : bit g M p q=false) (j : ℕ) :
    total g M p q (j+1)≤(lista g M p q).card*(j+1)^grado g M p q := by
  rw [suma u,←smul_eq_mul,←sum_const]
  refine sum_le_sum fun b h=>?_
  have l : b.1≤grado g M p q := le_sup (f:=Prod.fst) h
  exact (palabras ..).trans ((Nat.choose_le_pow ..).trans
    ((Nat.pow_le_pow_left (Nat.le_succ j) _).trans (Nat.pow_le_pow_right (by omega) l)))

end CodexBAvocetasPocasEnCadaFecha
#print axioms CodexBAvocetasPocasEnCadaFecha.palabras
#print axioms CodexBAvocetasPocasEnCadaFecha.pocas
