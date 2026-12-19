import Elegidas
import Progresiones

/-!
  Los sucesos de visita y la ley de mínimos conservan la misma masa
  para progresiones finitas cuyo módulo y residuo pueden cambiar.
-/
namespace Seleccion
open Finset Filter Topology CollatzLocal CollatzLocal.Power CollatzLocal.Narrow.TailDensity
open CollatzLocal.Descent Auditoria Auditoria.Arbol TresPistas
open scoped Classical
noncomputable section
local notation "ℓ" => Ritmo.rango
variable {M N k C x y a b d : ℕ} {U V F : ℕ → Prop} {p : ℝ} {r : ℕ → ℕ}
variable {A : ℕ → ℕ} {R : ℕ → ℕ → ℕ}
open Raices IgualdadIdentitaria

theorem por_clase (hf : Estable F) (hp : Ceiling.CommonDensity F p) : Uniforme F p :=
  todas (m:=0) (fun x _ => ⟨hf _ _ (un_paso x).simetria,hf _ _ (un_paso x)⟩) hp

theorem todas_las_clases (F : ℕ → Prop) : Uniforme (Color F) (ley F) :=
  por_clase (color_estable F) (limite F)

theorem por_residuo {u : ℕ} (h : u ∈ padres) : Uniforme (Marca MF u) (carga u) :=
  por_clase (marca_estable _ _) (marca h)

theorem unidad : Uniforme LlegaA1 (atomo 1) :=
  por_clase (fun _ _ he hx => (mismo_destino (identicos.mpr he)).mp hx) destino

theorem cruce {n : ℕ} {v : ℝ} (hn : 19+n≤640) (h : Record.Fraction (19+n) v) :
    (∃ p, v<p ∧ Uniforme (Record.Enters (19+n)) p) ∧
    (∃ p, v<p ∧ Uniforme (Letras.Reunidos n) p) := by
  obtain ⟨p,hp,hu⟩ := Letras.todos h
  obtain ⟨q,hq,hv⟩ := Raices.masa h
  rw [Letras.conserva_masa]
  exact ⟨⟨p,hp,todas (m:=2^640) (Record.stable_enters hn) hu⟩,
    ⟨q,hq,por_clase (estable _) hv⟩⟩

theorem movil547 :
    (∃ p, 999021760/1000000000<p ∧ Uniforme (Record.Enters 547) p) ∧
    (∃ p, 999021760/1000000000<p ∧ Uniforme (Letras.Reunidos 528) p) :=
  cruce (n:=528) (by decide) Capas.Energia.visita547

theorem movil640 :
    (∃ p, 999842924/1000000000<p ∧ Uniforme (Record.Enters 640) p) ∧
    (∃ p, 999842924/1000000000<p ∧ Uniforme (Letras.Reunidos 621) p) :=
  cruce (n:=621) (by decide) Capas.Energia.visita640

theorem raiz_grande : Tendsto (fun N => Real.sqrt (ℓ N)) atTop atTop := by
  refine tendsto_atTop.mpr fun v => ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp RelojesLibres.crece).eventually
    (eventually_ge_atTop (v^2))] with n hn
  exact (le_abs_self v).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hn))

def LigeraEnBits (D : ℕ → ℕ) :=
  Tendsto (fun N => (D N:ℝ)/Real.sqrt (ℓ N)) atTop (𝓝 0)

theorem paso_padres {D : ℕ → ℕ} (hd : LigeraEnBits D) :
    Ligera (fun N => MF*2^D N) := by
  have hp : 0<MF := by decide
  refine ⟨fun N => by positivity,?_⟩
  have he : Tendsto (fun N => 22/Real.sqrt (ℓ N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop raiz_grande
  have hs := he.add hd
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun N => ?_)
  have h : MF*2^D N < 2^(20+D N) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  have ht := Nat.log_lt_of_lt_pow (by positivity : MF*2^D N≠0) h
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  unfold bits Ritmo.rango
  exact_mod_cast (show Nat.log 2 (MF*2^D N)+2 ≤ 22+D N by omega)

theorem subfamilia {D : ℕ → ℕ} (hd : LigeraEnBits D)
    {B P : ℕ → ℕ → ℕ} (hb : ∀ N i, B N i < 2^D N) (hp : ∀ N i, P N i ∈ padres)
    (hf : Uniforme F p) :
    Tendsto (fun N => proportion
      (fun i => F (P N i + MF*(B N i + 2^D N*i))) N) atTop (𝓝 p) := by
  have hr : Elige (fun N => MF*2^D N) (fun N i => P N i + MF*B N i) := by
    intro N i
    have hh := (en_rango (hp N i)).2
    have hv := Nat.mul_le_mul_left MF (Nat.succ_le_of_lt (hb N i))
    rw [Nat.mul_succ] at hv
    dsimp only
    omega
  refine (hf (paso_padres hd) hr).congr' (Eventually.of_forall fun N => ?_)
  unfold tasaElegida muestra
  exact congrArg (fun g => proportion g N) (funext fun i => congrArg F (by ring))

end
#print axioms todas_las_clases
#print axioms por_residuo
#print axioms unidad
#print axioms cruce
#print axioms movil547
#print axioms movil640
#print axioms paso_padres
#print axioms subfamilia
end Seleccion
