import CodexBSumaFiltro

/- Codex B · Un representante por destino finito. En cada
   clase sin repeticiones queda una sola hoja mínima. -/
namespace CodexBPrimerasHojas
open Salidas Finset CodexBCancelarV CodexBHojaV CodexBReglasHojas
open CodexBEntrada CodexBMedidaV CodexBFiltroHoja CodexBSumaFiltro
open CodexBReglaV hiding corta
open IgualdadIdentitaria Filter Topology
variable {s t : Finset ℕ} {x y d n : ℕ}

theorem baja (h : x≤y) : peso y≤peso x := by
  unfold peso
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)

theorem reemplaza {f : ℕ → ℕ} (h : Set.InjOn f ↑s) (l : ∀ x∈s, f x≤x)
    (a : s.image f⊆t) : valor peso s≤valor peso t := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=peso) a (fun _ _ _=>(precio _).le))
  rw [sum_image h]
  exact sum_le_sum (fun _ p=>baja (l _ p))

theorem destino (p : Hoja x) (h : 2< iterar d x) :
    ∃ y, Temprana d y ∧ y≤x ∧ iterar d x=iterar d y := by
  have e : ∃ y, Hoja y ∧ iterar d x=iterar d y := ⟨x,p,rfl⟩
  obtain ⟨u,g⟩ := Nat.find_spec e
  exact ⟨_,⟨u,g ▸ h,fun z l t a=>Nat.find_min e l ⟨t,g.trans a⟩⟩,
    Nat.find_min' e ⟨p,rfl⟩,g⟩

theorem primero (n : ℕ) :
    valor peso (lista Temprana n)=maximo (Activas Reloj) peso n := by
  classical
  obtain ⟨p,u⟩ := apta filtroR n
  refine le_antisymm (domina peso ⟨p,(CodexBSumaFiltro.regla filtroR).unica u,
    fun x h=>⟨(u x h).1,(u x h).2.1⟩⟩) ?_
  obtain ⟨s,h,e⟩ := testigo (CodexBReglasHojas.regla debil) peso n
  rw [e]
  choose! f g using (fun x (a : x∈s)=>destino (h.2.2 x a).1 (h.2.2 x a).2)
  refine reemplaza (f:=f) ?_ (fun x a=>(g x a).2.1) ?_
  · intro x a y b t
    exact h.2.1 x a y b ((g x a).2.2.trans ((congrArg (iterar _) t).trans (g y b).2.2.symm))
  intro y a
  obtain ⟨x,b,rfl⟩ := mem_image.mp a
  exact miembro.mpr ⟨(g x b).2.1.trans_lt (h.1 x b).2,(g x b).1⟩

theorem minima (p : Hoja x) (g : ¬Repite x) :
    ∃ y, Minima y ∧ y≤x ∧ Identicos x y := by
  classical
  have e : ∃ y, Hoja y ∧ Identicos x y := ⟨x,p,identicos_refl _⟩
  obtain ⟨u,h⟩ := Nat.find_spec e
  exact ⟨_,⟨u,mt (clase h).mpr g,fun y l t=>Nat.find_min' e ⟨l,identicos_trans h t⟩⟩,
    Nat.find_min' e ⟨p,identicos_refl _⟩,h⟩

theorem solas : limite (Cada Sola) peso=larga := by
  classical
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_,∅,⟨by simp,(CodexBSumaFiltro.regla filtroV).vacia⟩,rfl⟩ ?_
    rintro _ ⟨s,p,rfl⟩
    exact debajo (CodexBReglasHojas.regla fuerte) carga ⟨p.1,fun d=>completa (p.2 d)⟩
  refine csSup_le ⟨_,∅,⟨by simp,(CodexBReglasHojas.regla fuerte).vacia⟩,rfl⟩ ?_
  rintro _ ⟨s,p,rfl⟩
  have h := olvida p
  choose! f g using (fun x (a : x∈s)=>minima (CodexBReglasHojas.hojas p a)
    (escapa h a (CodexBReglasHojas.hojas p a)))
  have u : Set.InjOn f ↑s := by
    intro x a y b e
    apply CodexBHojaV.separa h a b (CodexBReglasHojas.hojas p a) (CodexBReglasHojas.hojas p b)
    exact identicos_trans (g x a).2.2 (identicos_symm (e.symm ▸ (g y b).2.2))
  have v : ∀ y∈s.image f, Minima y := by
    intro y b
    obtain ⟨x,a,rfl⟩ := mem_image.mp b
    exact (g x a).1
  refine (reemplaza u (fun x a=>(g x a).2.1) Subset.rfl).trans ?_
  exact debajo (CodexBSumaFiltro.regla filtroV) carga
    ⟨fun _ a=>positiva (v _ a).1,fun d _ a=>CodexBFiltroHoja.unica.mpr (v _ a) d⟩

end CodexBPrimerasHojas

#print axioms CodexBPrimerasHojas.primero
#print axioms CodexBPrimerasHojas.minima
#print axioms CodexBPrimerasHojas.solas

