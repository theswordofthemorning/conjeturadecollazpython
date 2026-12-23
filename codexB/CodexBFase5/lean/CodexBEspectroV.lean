import CodexBIntervalosV

/- Codex B · Ley de los extremos. Al subir por los récords de un
   origen fijo, el precio inverso máximo de las cimas pares del árbol
   converge al factor de la clase. -/
namespace CodexBEspectroV
open Salidas Reinicios CodexBArbolCima CodexBPesoArbol CodexBBandasV
open CodexBIntervalosV CodexBConstanteClase Filter Topology
variable {b x y i : ℕ} {u : ℝ}

def precios (b : ℕ) : Set ℝ :=
  {a | ∃ y i, y%6=2 ∧ Llega b i y ∧ inverso y i=a}

noncomputable def maximo (b : ℕ) := sSup (precios b)

theorem finito (b : ℕ) : (precios b).Finite := by
  apply ((Set.finite_Iic (b+1)).prod (Set.finite_Iic b) |>.image
    (fun t=>inverso t.1 t.2)).subset
  rintro _ ⟨y,i,g,e,rfl⟩
  exact ⟨(y,i),⟨tope (fin e),profundidad e⟩,rfl⟩

theorem identidad (e : Llega b i y) :
    inverso y i*((b:ℝ)+1)=razon y i*y := by
  have a := pos (fin e)
  rw [inverso,razon,e.1]
  push_cast
  field_simp

theorem superior (z : Zona b x) (g : y%3≠0) (e : Llega b i y) :
    inverso y i*((b:ℝ)+1)≤factor x*y := by
  rw [identidad e]
  exact mul_le_mul_of_nonneg_right (le_csSup (acotado x)
    ⟨y,i,b,existe z e,g,e,rfl⟩) (by positivity)

theorem cota (z : Zona b x) (a : u∈precios b) : u≤factor x := by
  obtain ⟨y,i,g,e,rfl⟩ := a
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<(b:ℝ)+1 by positivity)
  refine (superior z (by omega) e).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast tope (fin e)) ?_)
  exact le_trans zero_le_one (limites (pos z)).1.le

theorem acota (z : Zona b x) : maximo b≤factor x := by
  rcases (precios b).eq_empty_or_nonempty with e|w
  · rw [maximo,e,Real.sSup_empty]
    exact zero_le_one.trans (limites (pos z)).1.le
  exact csSup_le w (fun _=>cota z)

theorem sube (a : 0<x) (l : u<factor x) :
    ∃ A, ∀ b≥A, Zona b x → u<maximo b := by
  have t := max_lt l (lt_trans zero_lt_one (limites a).1)
  obtain ⟨A,_,v⟩ := llena a (le_max_right u 0) t le_rfl
  refine ⟨A,?_⟩
  intro b f z
  obtain ⟨i,w,S,k,r⟩ := v b 0 z (by simpa using f.trans (Nat.le_succ b))
  obtain ⟨y,m⟩ := Finset.card_pos.mp ((by positivity : 0<4^0).trans_le k)
  obtain ⟨g,e,_,j,_⟩ := r _ m
  exact (lt_of_le_of_lt (le_max_left _ _) j).trans_le
    (le_csSup (finito b).bddAbove ⟨y,i,g,e,rfl⟩)

def alturas (x : ℕ) : Filter ℕ := atTop ⊓ 𝓟 {b | Zona b x}

theorem limite (a : 0<x) : Tendsto maximo (alturas x) (𝓝 (factor x)) := by
  rw [alturas,tendsto_order]
  exact ⟨fun _ l=>eventually_inf_principal.mpr (eventually_atTop.mpr (sube a l)),
    fun _ l=>eventually_inf_principal.mpr (Eventually.of_forall fun _ g=>(acota g).trans_lt l)⟩

end CodexBEspectroV

#print axioms CodexBEspectroV.finito
#print axioms CodexBEspectroV.acota
#print axioms CodexBEspectroV.limite

