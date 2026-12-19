import VentanasComunes

/-!
  Se paga una sola vez la posibilidad de escoger un intervalo después
  de ver la separación. Se puede reiniciar el estado en cada intervalo.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

def margen (k n : ℕ) := Real.sqrt ((n:ℝ)*(2*Real.log ((k:ℝ)+1)))

namespace Juego
variable {α : Type} (J : Juego α)

theorem tramo (s : α) (k : ℕ) (hn : 0<n) :
    Ley n (fun x => margen k n ≤ |J.saldo s n x|) (2*(1/((k:ℝ)+1)^4)) := by
  refine ⟨fun i x => by dsimp only; rw [J.periodico],?_⟩
  have ht : (0:ℝ)≤Real.log ((k:ℝ)+1) := Real.log_nonneg (by simp)
  let a := margen k n / n
  have he : margen k n=(n:ℝ)*a := (mul_div_cancel₀ _ (by positivity)).symm
  have ha : a^2 * n = 2*Real.log ((k:ℝ)+1) := by
    unfold a margen
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  rw [he]
  apply (J.controla s n (show 0≤a by unfold a margen; positivity)).trans
  have h : -2*(n:ℝ)*a^2=-((4:ℕ)*Real.log ((k:ℝ)+1)) := by
    push_cast
    linarith only [ha]
  rw [h,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by positivity),one_div]

def malaVentana (s : α) (k x : ℕ) :=
  ∃ p∈intervalos k, margen k p.2 ≤ |J.saldo s p.2 (iterar p.1 x)|

theorem todas (s : α) (k : ℕ) :
    Ley k (J.malaVentana s k) (2*(1/((k:ℝ)+1)^2)) :=
  reducir (Q:=fun p x => margen k p.2 ≤ |J.saldo s p.2 x|)
    (fun _ hp => J.tramo s k (entrada.mp hp).1)

theorem dentro {s : α} (ha : ¬J.malaVentana s k x) (hn : 0<n) (ht : i+n≤k) :
    |J.saldo s n (iterar i x)| < margen k n := by
  exact lt_of_not_ge (fun h => ha ⟨(i,n),entrada.mpr ⟨hn,ht⟩,h⟩)

theorem serie (s : α) (hw : Odd w) (c : ℕ) (hm : 0<m) :
    Summable (costeQ (fun x => J.malaVentana s (plazo m x) (c+w*x))) :=
  (rara_ley (J.todas s)).serie hw c hm

end Juego

#print axioms Juego.tramo
#print axioms Juego.todas
#print axioms Juego.dentro
#print axioms Juego.serie
end
end Baile
