import CodexBAvocetasHastaLaPrimeraSalida

/- Codex B · R979 · Avocetas. Si en el resto fijado falta la repetición, hay una sucesión de salidas con todos los denominadores ternarios consecutivos, tiempos no decrecientes y restos compatibles. -/
namespace CodexBAvocetasLaOtraPosibilidad
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad seis)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasLaPosicionDistinta (Punto Distinta Sale una)
open CodexBAvocetasElCambioQueSeElige (par crea interior activa sale)
open CodexBAvocetasDividirDentroDeTresPisos (giro queda resto)
open CodexBAvocetasTransportarLosTresBits (avanza alternativa)
open CodexBAvocetasLaVueltaExactaDeLaDistinta (vuelta paso suma dentro inversa caracteriza regreso)
open CodexBAvocetasUnaVueltaSinSalidas (Limpia Persiste Cambio conserva bloque rompe)
open CodexBAvocetasUnaCadenaPeriodicaForzada (posiciones reglas repite periodica altura cadena)
open CodexBAvocetasElPeriodoMinimoDeLasReglas (minimo)
open CodexBAvocetasUnaCadenaEnCadaAltura (Cadena)
open CodexBAvocetasLasDosColasPeriodicas (Periodica)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s t : ℕ} {f g : Fila}
open CodexBAvocetasElRestoQueSobrevive (En Viva mantiene sube siguiente futuro)
open CodexBAvocetasHastaLaPrimeraSalida (Salto Repite primera compatible)
def Escapa (f : Fila) (a l k : ℕ) (S Z : ℕ → ℕ) :=
  (∀ n, En f a l (S n) (k+n) (Z n)) ∧
  ∀ n, Salto f (S n) (k+n) (Z n) (S (n+1)) (Z (n+1))

variable {S Z : ℕ → ℕ}

theorem construye (p : En f a l s k z) (q : ¬Repite f a l) :
    ∃ S Z, S 0=s ∧ Z 0=z ∧ Escapa f a l k S Z := by
  let X := {v : ℕ × ℕ × ℕ // En f a l v.1 v.2.1 v.2.2}
  have g (v : X) : ∃ t y, Salto f v.val.1 v.val.2.1 v.val.2.2 t y ∧
      En f a l t (v.val.2.1+1) y :=
    primera v.property (fun b=>q ⟨_,_,_,v.property,b⟩)
  choose T L r b using g
  let F (v : X) : X := ⟨(T v,v.val.2.1+1,L v),b v⟩
  let Y (n : ℕ) := F^[n] (⟨(s,k,z),p⟩ : X)
  have paso (n : ℕ) : Y (n+1)=F (Y n) := Function.iterate_succ_apply' ..
  have al (n : ℕ) : (Y n).val.2.1=k+n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [paso];change (Y n).val.2.1+1=k+(n+1);omega
  refine ⟨fun n=>(Y n).val.1,fun n=>(Y n).val.2.2,rfl,rfl,?_,?_⟩
  · intro n
    rw [←al n]
    exact (Y n).property
  intro n
  dsimp only
  rw [paso,←al n]
  exact r _

theorem tiempos (v : Escapa f a l k S Z) : Monotone S :=
  monotone_nat_of_le_succ (fun n=>(v.2 n).1)

theorem prefijos (v : Escapa f a l k S Z) (p : i≤j) :
    2^(S j)*Z j≡2^(S i)*Z i [MOD 3^(k+i)] := by
  induction j, p using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ n h ih =>
    exact ((compatible (v.2 n)).of_dvd (pow_dvd_pow _ (Nat.add_le_add_left h k))).trans ih

end CodexBAvocetasLaOtraPosibilidad
#print axioms CodexBAvocetasLaOtraPosibilidad.construye
#print axioms CodexBAvocetasLaOtraPosibilidad.tiempos
#print axioms CodexBAvocetasLaOtraPosibilidad.prefijos
