import CodexBComparaHojas

/- Codex B · La igualdad entre dos límites calculados sobre las
   mismas hojas equivale a Collatz. El valor de la lista sin V
   detecta las fugas incluso si se permiten ciclos ajenos. -/
namespace CodexBIgualdadV
open Salidas Finset CodexBColaV CodexBMedidaV CodexBCancelarV CodexBDefectoV
open CodexBEntrada CodexBSincronia CodexBReglasHojas CodexBHojaV CodexBComparaHojas
open IgualdadIdentitaria CodexBIdentidad Filter Topology
open CodexBReglaV hiding corta
variable {s : Finset ℕ} {x y i j n : ℕ}

theorem corta_cero : Collatz ↔ corta=0 := by
  constructor
  · intro g
    apply sin_nadie _ debil
    intro s p
    exact eq_empty_iff_forall_notMem.mpr (fun x h=>nadie p h
      ((llega_a_1_iff _).mp (g _ (p.1 _ h))))
  intro e
  by_contra! f
  obtain ⟨x,_,t,g,_⟩ := CodexBCancelarTotal.ajeno f
  obtain ⟨y,r,l,_⟩ := hay t
  have q : 0<y := by unfold Hoja at r;omega
  have u : ∀ d, 2< iterar d y := (fuera q).mp (fun a=>g (identicos_trans l a))
  have m : Fija (Activas Reloj) {y} := by
    refine ⟨by simpa,fun d=>⟨?_,?_⟩⟩
    · simp [Reloj]
    simpa using (show Hoja y ∧ 2< iterar d y from ⟨r,u d⟩)
  have v : peso y≤corta := by simpa [valor,corta] using debajo (regla debil) carga m
  exact (precio y).not_ge (v.trans_eq e)

theorem larga_cero : (∀ x, 0<x → Repite x) ↔ larga=0 := by
  constructor
  · intro g
    apply sin_nadie _ fuerte
    intro s p
    exact eq_empty_iff_forall_notMem.mpr (fun x h=>escapa (olvida p) h
      (CodexBReglasHojas.hojas p h) (g x (p.1 _ h)))
  intro e x q
  by_contra f
  obtain ⟨i,p⟩ := CodexBCancelarTotal.impar q
  obtain ⟨y,r,l,_⟩ := hay p
  have v : ¬Repite y := mt (clase (identicos_trans (QuinceMenos.adelante i x) l)).mpr f
  have z : 0<y := by unfold Hoja at r;omega
  have u := (fuera z).mp (fun a=>v ((clase a).mpr ⟨0,CodexBCancelarTotal.uno⟩))
  have m : Fija (Activas Cancela) {y} := by
    refine ⟨by simpa,fun d=>⟨(CodexBCancelarTotal.una _).mpr (fun t=>False.elim (v t)) d,?_⟩⟩
    simpa using (show Hoja y ∧ 2< iterar d y from ⟨r,u d⟩)
  have a : peso y≤larga := by simpa [valor,larga] using debajo (regla fuerte) carga m
  exact (precio y).not_ge (a.trans_eq e)

theorem iguales : Collatz ↔ corta=larga := by
  constructor
  · intro h
    have g := corta_cero.mp h
    have l : 0≤larga := cero fuerte
    linarith only [g,l,brecha]
  intro h
  apply corta_cero.mpr
  have l : 0≤larga := cero fuerte
  linarith only [h,l,brecha]

noncomputable def diferencia (n : ℕ) :=
  maximo (Activas Reloj) peso n-maximo (Activas Cancela) peso n

theorem limite : Tendsto diferencia atTop (𝓝 (corta-larga)) :=
  (CodexBMedidaV.exacto (regla debil) carga).sub (CodexBMedidaV.exacto (regla fuerte) carga)

theorem criterio : Collatz ↔ Tendsto diferencia atTop (𝓝 0) := by
  rw [iguales,←sub_eq_zero]
  exact ⟨fun h=>h ▸ limite,fun t=>tendsto_nhds_unique limite t⟩

end CodexBIgualdadV

#print axioms CodexBIgualdadV.corta_cero
#print axioms CodexBIgualdadV.larga_cero
#print axioms CodexBIgualdadV.iguales
#print axioms CodexBIgualdadV.criterio

