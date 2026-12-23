import CodexBPlazoCinco

/- Codex B · Distribución del test finito entre todos los enteros
   de una progresión. No se necesita saber a qué clase pertenece x
   para comprobar la condición que se cuenta. -/
namespace CodexBDensidadPlazo
open Salidas Real Filter Topology CodexBClaseComun CodexBPlazoCinco
open CodexBCasiEnClase CodexBMediaComun CodexBDiscrepancia
open CodexBMargenMinimo CodexBCifrasMargen
variable {P Q : ℕ → Prop} {z k a b x : ℕ} {μ p : ℝ}

theorem transfiere (h : Comun Q μ) (s : ∀ n, P n → Q n)
    (t : Comun (fun n=>Q n ∧ ¬P n) 0) : Comun P μ := by
  intro r u l
  have w := (h r u l).sub (t r u l)
  rw [sub_zero] at w
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le w (h r u l) _ (CodexBDensidadCero.domina s r u)
  intro n
  apply sub_le_iff_le_add.mpr
  unfold media
  rw [←add_div,←Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply aproxima
  intro i g
  by_cases v : P (r+u*i)
  · exact .inl v
  exact .inr ⟨g,v⟩

theorem sube (p : 0<x) (l : a≤b) (h : Pasa z k a x) : Pasa z k b x := by
  obtain ⟨i,u,j,w,t,q⟩ := h
  exact ⟨i,u,j,w,t,q.trans_le (Nat.pow_le_pow_right p l)⟩

theorem cero (z k : ℕ) : Comun (Pasa z k 0) 0 := by
  apply CodexBDensidadCero.menor (eventualmente (Eventually.of_forall (fun _ : ℕ=>True.intro)))
  rintro x ⟨i,_,j,_,_,g⟩ _
  rw [pow_zero] at g
  exact (not_lt_of_ge (show 0<10^gasto x z i j by positivity)) g

theorem positivo {k a : ℕ} (l : 0<a) (h : Pasa z k a x) : 0<x := by
  by_contra! p
  have s := (correcto h).2
  rw [Nat.eq_zero_of_le_zero p,zero_pow l.ne'] at s
  exact (Nat.not_lt_zero _) s

theorem cuatro (z a : ℕ) : Comun (Pasa z 4 a) 0 := by
  apply CodexBDensidadCero.menor (CodexBPlazoCinco.cuatro z)
  rintro i h
  refine ⟨(correcto h).1,?_⟩
  obtain ⟨d,b,e,_,t,_⟩ := h
  exact fun f=>f d b e t

theorem llena (v : 0<z) (h : Comun (Clase z) μ) (g : Tasa z p) (l : p<corte a)
    (t : a≤b) : Comun (Pasa z 5 b) μ := by
  apply transfiere h (fun _ q=>(correcto q).1)
  change Casi z (Pasa z 5 b)
  apply ((CodexBPlazoCinco.todas v).y (bajo g l)).desde
  filter_upwards [eventually_gt_atTop 0] with n y
  exact fun _ r=>sube y t ((r.1 a).mpr r.2)

theorem vacia (g : Tasa z p) (l : corte b<p) (t : a≤b) :
    Comun (Pasa z 5 a) 0 := by
  by_cases q : 0<a
  · apply CodexBDensidadCero.menor (sobre g l)
    exact fun _ r=>⟨(correcto r).1,fun f=>f.not_ge (correcto (sube (positivo q r) t r)).2.le⟩
  rw [Nat.eq_zero_of_not_pos q]
  exact cero _ _

end CodexBDensidadPlazo
#print axioms CodexBDensidadPlazo.transfiere
#print axioms CodexBDensidadPlazo.cero
#print axioms CodexBDensidadPlazo.cuatro
#print axioms CodexBDensidadPlazo.llena
#print axioms CodexBDensidadPlazo.vacia
