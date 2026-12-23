import CodexBReferenciaDeV
import CodexBSaltoPlazo

/- Codex B · La comparación de una lista con una sola referencia
   recupera en densidad toda la clase de esa referencia. Las fechas
   están acotadas antes de conocer la clase. -/
namespace CodexBGrupoLogaritmico
open Hienas Salidas Reinicios Real Filter Topology Finset IgualdadIdentitaria
open CodexBClaseComun CodexBCasiEnClase CodexBMediaComun CodexBDiscrepancia
open CodexBPruebaPorReferencia CodexBPlazoCinco
variable {x y z r u D : ℕ} {P Q : ℕ → Prop} {p : ℝ}

def reloj (x : ℕ) := 2*plazo 5 x
def SeUne (z x : ℕ) := Toca C z x (reloj x) (reloj x)

instance (z x : ℕ) : Decidable (SeUne z x) := by
  unfold SeUne Toca
  infer_instance

theorem monotono (h : x≤y) : reloj x≤reloj y :=
  Nat.mul_le_mul_left _ (Nat.log_mono_right (Nat.pow_le_pow_left h _))

theorem identidad (e : SeUne z x) : Clase z x :=
  identicos_symm (CodexBReferenciaDeV.encuentro e)

theorem cubre (v : 0<z) : Casi z (SeUne z) := by
  apply (cinco v).para
  rintro n _ ⟨i,p,j,q,t,_⟩
  have a := CodexBTrazo.cota i n
  have b := CodexBTrazo.cota j z
  refine ⟨j+peso j z,by unfold reloj;omega,i+peso i n,by unfold reloj;omega,?_⟩
  rw [CodexBSaldoAtajo.mapa,CodexBSaldoAtajo.mapa,t]

theorem masa (v : 0<z) (h : Comun (Clase z) p) : Comun (SeUne z) p :=
  CodexBDensidadPlazo.transfiere h (fun _ t=>identidad t) (cubre v)

theorem termina (g : Collatz) (v : 0<z) : Comun (fun x=>¬SeUne z x) 0 := by
  have p : ∀ᶠ x in atTop, Clase z x := by
    filter_upwards [eventually_gt_atTop 0] with n h
    exact identicos_trans ((llega_a_1_iff _).mp (g n h))
      (identicos_symm ((llega_a_1_iff _).mp (g z v)))
  apply CodexBDensidadCero.menor (CodexBDensidadCero.union (cubre v) (eventualmente p))
  intro x e
  by_cases t : Clase z x
  · exact .inl ⟨t,e⟩
  exact .inr t

theorem menor (N : ℕ) (e : ∀ n<N, P n → Q n) : media P N≤media Q N := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x h
  obtain ⟨p,t⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨p,e x (mem_range.mp p) t⟩

def Falta (z D x : ℕ) := ¬Toca C z x D D

noncomputable def fuera (r u z D N : ℕ) := media (sobre (Falta z D) r u) N

theorem plazo_comun (g : Collatz) (v : 0<z) (r : ℕ) (l : 0<u) :
    Tendsto (fun N=>fuera r u z (reloj (r+u*N)) N) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>CodexBDensidadCero.positiva _ _) _ (termina g v r u l)
  intro N
  apply menor
  intro i k h t
  have e := monotono (Nat.add_le_add_left (Nat.mul_le_mul_left u k.le) r)
  exact h (mono t e e)

end CodexBGrupoLogaritmico
#print axioms CodexBGrupoLogaritmico.cubre
#print axioms CodexBGrupoLogaritmico.masa
#print axioms CodexBGrupoLogaritmico.termina
#print axioms CodexBGrupoLogaritmico.plazo_comun
