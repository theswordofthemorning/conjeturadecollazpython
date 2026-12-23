import CodexBTechosSimultaneos

/- Codex B · Fuera de un único conjunto de techos, todas las parejas
   que ya se reunieron salen por una V que tiene los dos nombres.
   La afirmación lleva también hasta el pie común de J, L y L*. -/
namespace CodexBMismaSalida
open Salidas CodexBComponente CodexBPrimerExceso CodexBFranja CodexBCima
open CodexBDesfaseV CodexBTechosSimultaneos CodexBCostoConjunto CodexBEntrada
open CodexBParejaFranja CodexBPermanentePrecio CodexBUveReal CodexBVertice
open CodexBReencuentroV CodexBRecordPrecio
variable {m v x b P D j : ℕ}

def Buena (b m v : ℕ) :=
  ∃ P, b<P ∧ 2*P≤3*b+1 ∧ Sale b m P ∧ Sale b v P ∧
    EsV (2*P) ∧ Pasa m P ∧ Pasa v P ∧ Fisico P m ∧ Precio P v ∧
    ∃ y, Sube y P ∧ Sube P (cima y) ∧ Ambos m v y

theorem separados : Separados Permanente := by
  refine ⟨fun _ h=>h.1,?_⟩
  intro x y i j p q e
  have h := CodexBCentroFuga.unico p q ((CodexBIdentidad.shortcut _ _).mpr ⟨i,j,e⟩)
  subst y
  exact ⟨rfl,escapa p e⟩

theorem impar (g : Sale b x P) (l : x≤b) :
    2*P≤3*b+1 ∧ EsV (2*P) ∧ Pasa x P := by
  obtain ⟨j,u,w⟩ := hasta g
  have a := mayor g
  cases j with
  | zero => change x=P at u;omega
  | succ j =>
    have s := w j (by omega)
    rw [CodexBVisita.paso] at u
    refine ⟨?_,atraviesa u (by omega)⟩
    unfold T at u
    split at u <;> omega

theorem fisica (h : Par m v) (s : Sale b m P) (l : m≤b) (t : Sube P D) :
    Fisico D m := by
  have f := mayor s
  have d := orden t
  have a : Sale (D-1) m D := prolonga s (by omega)
    (por_primera t (by omega))
  refine ⟨h.1.1,by omega,a,?_⟩
  intro z p k g
  obtain ⟨i,r,_⟩ := hasta a
  obtain ⟨j,u,_⟩ := hasta g
  exact k.not_ge (h.1.2 z p ((CodexBIdentidad.shortcut _ _).mpr ⟨i,j,r.trans u.symm⟩))

theorem salida (h : Par m v) (u : Une b m v) (a : ¬Desfase v b) : Buena b m v := by
  obtain ⟨P,s⟩ := CodexBPermanencia.lejos (escapa h.2.1) b
  have w := CodexBComponenteAbierta.salida u.sim s
  obtain ⟨j,e,t⟩ := hasta s
  have f := mayor s
  have r : Record v j := by
    by_contra g
    exact a ⟨u.lados.2,j,⟨by omega,t⟩,g⟩
  have q := CodexBParejaFranja.cabeza h.2.1 r
  rw [e] at q
  have z := impar w u.lados.1
  refine ⟨P,f,z.1,w,s,z.2.1,z.2.2,(impar s u.lados.2).2.2,
    fisica h w u.lados.1 (.aqui P),q,?_⟩
  obtain ⟨x,d,g⟩ := pie (e ▸ marca h.2.1.1 r : P%3=2)
  obtain ⟨k,_,c,e'⟩ := extiende (correcta P).1 r e
  have q' := CodexBParejaFranja.cabeza h.2.1 c
  rw [e'] at q'
  obtain ⟨y,e'',l⟩ := finito (correcta P).2 (fisica h w u.lados.1 (correcta P).1) q'
  have f' := (correcta y).1
  rw [e''] at f'
  have eq := pie_unico d.2 l.1.1.2 (luego g (correcta P).1) f'
  subst x
  exact ⟨y,g,by rw [e''];exact (correcta P).1,l⟩

theorem exacta (h : Par m v) : Buena b m v ↔ Une b m v ∧ ¬Desfase v b := by
  refine ⟨?_,fun a=>salida h a.1 a.2⟩
  rintro ⟨P,f,_,w,s,_,_,_,_,q,_⟩
  have l : v≤b := by
    cases s with
    | fuera => have := (CodexBEtiquetasV.bajo_precio q).2.2;have := (CodexBEtiquetasV.vecino (CodexBEtiquetasV.bajo_precio q).1).2.1;omega
    | dentro l _ => exact l
  have t : m≤v := h.1.2 _ h.2.1.1 h.2.2
  refine ⟨CodexBComponenteAbierta.comun (t.trans l) l w s,?_⟩
  rintro ⟨_,i,a,g⟩
  obtain ⟨k,d,e⟩ := CodexBPrefijosPrecio.lider q
  have z := unico (desde a.2 (.fuera a.1)) s
  exact g ((escapa h.2.1 (e.trans z.symm)) ▸ (CodexBPrefijosPrecio.datos d).2)

theorem todas :
    (Summable (masa Permanente) ∧ ∑' b, masa Permanente b≤1856/9) ∧
    ∀ b, ¬Excepcion Permanente b → ∀ m v, Par m v → (Buena b m v ↔ Une b m v) :=
  ⟨suma separados,fun _ g _ _ h=>(exacta h).trans
    (and_iff_left (show ¬Desfase _ _ from fun q=>g ⟨_,h.2.1,q⟩))⟩

end CodexBMismaSalida

#print axioms CodexBMismaSalida.salida
#print axioms CodexBMismaSalida.exacta
#print axioms CodexBMismaSalida.todas
