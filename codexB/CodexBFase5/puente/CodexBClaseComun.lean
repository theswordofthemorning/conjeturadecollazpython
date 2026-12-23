import CodexBLeyClase
import CodexBLeyTriple
import Level.Descent.Landings.MeetingLaw

/- Codex B · Acoplamiento directo con la densidad de encuentro de Banthia,
   revisión 13d5a77337e26bec24e11c0b70c441deddf3a15c.
   El control del suplemento es independiente de esta compilación externa. -/
namespace CodexBClaseComun
open Filter Topology Finset IgualdadIdentitaria CollatzLocal.Ceiling
open CodexBMediaComun CodexBPeriodicas CodexBDiscrepancia
open CodexBLeyVuelta CodexBLeyClase CodexBDensidad
variable {u z : ℕ}

def Clase (z x : ℕ) := Identicos x z

theorem mapa (x j : ℕ) : camino j x=collatz^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [camino,ih,Function.iterate_succ_apply']
    rfl

theorem relacion (z x : ℕ) : Joins 0 z x ↔ Clase z x := by
  simp only [Joins,Clase,Identicos,mapa,Nat.zero_le,forall_const,true_and]

theorem positiva (h : 0<z) : ∃ μ, Comun (Clase z) μ ∧ 0<μ := by
  obtain ⟨μ,g,p,_⟩ := meeting_density (M:=0) h (fun _=>Nat.zero_le _)
  refine ⟨μ,?_,p⟩
  intro r a q
  apply (g a r q).congr'
  refine Eventually.of_forall (fun N=>?_ )
  classical
  apply congrArg (fun s : Finset ℕ=>(s.card:ℝ)/N)
  apply filter_congr
  intro i _
  rw [relacion,sobre,add_comm r]

theorem lectura (P : ℕ → Prop) (p : Respeta P) (r : ℕ) (g : 0<u) :
    ∃ δ, Tendsto (frecuencia P r u) atTop (𝓝 δ) ∧
      ∀ z, 0<z → Tendsto (condicionada P (Clase z) r u) atTop (𝓝 δ) := by
  obtain ⟨δ,t,w⟩ := todas p r g
  refine ⟨δ,t,fun z h=>?_⟩
  obtain ⟨μ,q,e⟩ := positiva h
  exact w _ μ q e

theorem formas_en_cada_clase (A : CodexBLeyVuelta.Forma → Prop) (r : ℕ) (g : 0<u) :
    ∃ δ, Tendsto (frecuencia (fun x=>A (forma x)) r u) atTop (𝓝 δ) ∧
      ∀ z, 0<z → Tendsto (condicionada (fun x=>A (forma x)) (Clase z) r u)
        atTop (𝓝 δ) :=
  lectura _ (fun _ _ a h=>by rw [comun a h]) r g

theorem periodos_en_cada_clase (A : Set ℕ) (r : ℕ) (g : 0<u) :
    ∃ δ, Tendsto (frecuencia (fun x=>∃ d∈A, Periodo x d) r u) atTop (𝓝 δ) ∧
      ∀ z, 0<z → Tendsto (condicionada (fun x=>∃ d∈A, Periodo x d) (Clase z) r u)
        atTop (𝓝 δ) := by
  apply lectura _ _ r g
  intro x y p t
  simp only [exacto p t]

open CodexBLeyTriple in
theorem tres_en_cada_clase (A : CodexBLeyVuelta.Forma → CodexBLeyVuelta.Forma → CodexBLeyVuelta.Forma → Prop) (r : ℕ) (g : 0<u) :
    ∃ δ, Tendsto (frecuencia (fun x=>A (forma x) (forma x) (forma x)) r u) atTop (𝓝 δ) ∧
      ∀ z, 0<z → Tendsto (condicionada
        (Observa (fun a b c=>A (orden a) (orden b) (orden c))) (Clase z) r u)
        atTop (𝓝 δ) := by
  obtain ⟨δ,a,b⟩ := CodexBLeyTriple.formas A r g
  refine ⟨δ,a.1,fun z p=>?_⟩
  obtain ⟨μ,q,e⟩ := positiva p
  exact b.2 _ μ q e

end CodexBClaseComun
#print axioms CodexBClaseComun.positiva
#print axioms CodexBClaseComun.lectura
#print axioms CodexBClaseComun.formas_en_cada_clase
#print axioms CodexBClaseComun.periodos_en_cada_clase
#print axioms CodexBClaseComun.tres_en_cada_clase
