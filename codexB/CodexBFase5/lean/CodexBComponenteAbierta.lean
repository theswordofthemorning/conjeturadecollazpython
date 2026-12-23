import CodexBComponente

/- Codex B · La igualdad de primera salida equivale a una reunión
   anterior a ella. Hay un único predecesor por debajo del techo. -/
namespace CodexBComponenteAbierta
open Salidas CodexBPrimerExceso CodexBComponente CodexBPotencialCaja
open CodexBFila CodexBPermanencia
variable {b c x y z s : ℕ}

theorem salida (h : Une b x y) (g : Sale b x s) : Sale b y s := by
  obtain ⟨_,⟨i,e,r⟩,⟨j,f,t⟩⟩ := h
  have w := tras (i:=i) (fun k l=>r k l.le) g
  rw [e,←f] at w
  exact desde (i:=j) (fun k l=>t k l.le) w

theorem anterior (l : x≤b) (g : Sale b x s) : ∃ u, Ruta b x u ∧ T u=s := by
  obtain ⟨i,e,t⟩ := hasta g
  have q := mayor g
  cases i with
  | zero => change x=s at e;omega
  | succ i =>
    rw [CodexBVisita.paso] at e
    exact ⟨_,⟨i,rfl,fun j h=>t j (by omega)⟩,e⟩

theorem comun (l : x≤b) (u : y≤b) (g : Sale b x s) (w : Sale b y s) :
    Une b x y := by
  obtain ⟨a,r,e⟩ := anterior l g
  obtain ⟨c,t,f⟩ := anterior u w
  have h := mayor g
  have v := r.lados.2
  have m := t.lados.2
  have q : a=c := by unfold T at e f;split_ifs at * <;> omega
  exact ⟨a,r,q ▸ t⟩

theorem libre (a : Activo b x) : Libre b x := by
  obtain ⟨s,p,l,g,q⟩ := a
  exact ⟨p,l,fun y r m e=>q y r m (salida e g)⟩

theorem lider (h : Libre b x) (g : Sale b x s) : Lider b s x :=
  ⟨h.1,h.2.1,g,fun y p r w=>h.2.2 y p r (comun h.2.1 (r.le.trans h.2.1) g w)⟩

theorem admite (h : Libre b x) : Admite x := by
  have p := h.1
  have l := h.2.1
  constructor
  · by_contra! e
    have q : T x<x := by unfold T;split <;> omega
    exact h.2.2 (T x) (by unfold T;split <;> omega) q
      (Ruta.paso l (cero (q.le.trans l))).une
  intro w
  let z := (2*x-1)/3
  have m : T z=x := by unfold z T;split <;> omega
  have q : z<x := by unfold z;omega
  exact h.2.2 z (by unfold z;omega) q
    (Ruta.paso (q.le.trans l) (by rw [m];exact cero l) : Ruta b z x).une.sim

theorem nace (h : Admite x) : Libre x x := libre (CodexBPrimerExceso.nace h)

theorem permanente (p : 0<x) :
    Raices.Minimo x ↔ ∀ b, x≤b → Libre b x := by
  constructor
  · exact fun g b l=>⟨p,l,fun y u r w=>r.not_ge (g.2 y u w.clase)⟩
  intro h
  refine ⟨p,?_⟩
  intro y u e
  obtain ⟨b,m⟩ := CodexBComponente.clase e
  exact le_of_not_gt (fun t=>(h b m.lados.1).2.2 y u t m)

theorem falta (h : Admite x) : (¬∃ b, Pierde b x) ↔ Raices.Minimo x := by
  rw [permanente (by have := h.1;omega)]
  constructor
  · intro q b p
    induction b, p using Nat.le_induction with
    | base => exact nace h
    | succ b _ ih => by_contra v;exact q ⟨b,ih,v⟩
  rintro h ⟨b,f,w⟩
  exact w (h _ (f.2.1.trans (Nat.le_succ b)))

end CodexBComponenteAbierta

#print axioms CodexBComponenteAbierta.comun
#print axioms CodexBComponenteAbierta.admite
#print axioms CodexBComponenteAbierta.permanente
#print axioms CodexBComponenteAbierta.falta
