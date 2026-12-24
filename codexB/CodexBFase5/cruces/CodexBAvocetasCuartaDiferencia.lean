import CodexBAvocetasLosDoceOrigenes

/- Codex B · R814 · Avocetas. Desde profundidad 74 el total de las doce familias tiene cuarta diferencia 486 al cubo, con separación 486. Es una cota inferior universal del conteo real. -/
namespace CodexBAvocetasCuartaDiferencia
open Finset
open CodexBAvocetasCuentaDeUnaFibra (cuenta)
open CodexBAvocetasPeriodoDeUnDestino (periodo)
open CodexBAvocetasDiferenciasDeUnConteo (delta dif)
open CodexBAvocetasQuePesosDesaparecen (capa)
open CodexBAvocetasLosDoceOrigenes (doce datos total formula unica_alta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

theorem traslado (P w y b k j : ℕ) :
    delta P (fun t=>(cuenta (t+b) w y:ℤ)) k j = dif P k w (j+b) y := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [delta,CodexBAvocetasDiferenciasDeUnConteo.siguiente,ih,ih,add_right_comm j b P]

theorem cuarta (j : ℕ) :
    delta 486 (fun t=>(total t:ℤ)) 4 j=(486:ℤ)^3 := by
  have t : (fun k=>(total k:ℤ))=
      (fun k=>∑ a ∈ doce,(cuenta (k+(74-a.1)) a.2.1 a.2.2:ℤ)) := by
    funext k
    rw [formula,Nat.cast_sum]
  rw [t,CodexBAvocetasDiferenciasDeUnConteo.suma doce
    (fun a k=>(cuenta (k+(74-a.1)) a.2.1 a.2.2:ℤ))]
  have z : ∑ a ∈ doce,(if a.2.1=4 then (486:ℤ)^3 else 0)=(486:ℤ)^3 := by
    rw [←sum_filter,sum_const,unica_alta.1,one_smul]
  apply Eq.trans _ z
  refine sum_congr rfl fun a e=>?_
  rw [traslado]
  exact capa (W:=3) (datos e).2.2 _ _ (datos e).1.1.1

set_option maxRecDepth 8000 in
theorem lee (f : ℕ → ℕ) (j : ℕ) (g : delta 486 (fun t=>(f t:ℤ)) 4 j=(486:ℤ)^3) :
    f (j+1944)+6*f (j+972)+f j=4*f (j+1458)+4*f (j+486)+114791256 := by
  norm_num [delta,add_assoc] at g
  omega

theorem cinco (j : ℕ) :
    total (j+1944)+6*total (j+972)+total j=
    4*total (j+1458)+4*total (j+486)+114791256 := lee total j (cuarta j)

end CodexBAvocetasCuartaDiferencia
#print axioms CodexBAvocetasCuartaDiferencia.traslado
#print axioms CodexBAvocetasCuartaDiferencia.cuarta
#print axioms CodexBAvocetasCuartaDiferencia.cinco
