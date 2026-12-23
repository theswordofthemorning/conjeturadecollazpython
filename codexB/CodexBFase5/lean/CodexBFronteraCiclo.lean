import CodexBCambiosCiclo
import CodexBCierreCima

/- Codex B · El cambio de etiqueta de una componente cerrada
   es un mínimo simultáneo en el origen y la excursión completa. -/
namespace CodexBFronteraCiclo
open Salidas CodexBComponente CodexBPrimerExceso CodexBComponenteAbierta
open CodexBCambiosCiclo CodexBEntrada CodexBFila CodexBCima CodexBRecorrido
open CodexBVuelta CodexBListaCompleta CodexBSaldoCompleto IgualdadIdentitaria
variable {b c m n x y s : ℕ}

def Cabe (b x : ℕ) : Prop := ∀ j, iterar j x≤b
def Maximo (P x : ℕ) : Prop := Cabe P x ∧ ∃ j, iterar j x=P
def Primero (b x : ℕ) : Prop :=
  0<x ∧ Cabe b x ∧ ∀ y, 0<y → Identicos x y → Cabe b y → x≤y

theorem no_sale (h : Cabe b x) (r : Sale b x y) : False := by
  obtain ⟨i,e,_⟩ := hasta r
  exact (mayor r).not_ge (e ▸ h i)

theorem transmite (h : Cabe b x) (e : Une b x y) : Cabe b y :=
  acota (fun _ r=>no_sale h (salida e.sim r))

theorem une (h : Cabe b x) (u : Cabe b y) (e : Identicos x y) : Une b x y := by
  obtain ⟨i,j,f⟩ := (CodexBIdentidad.shortcut _ _).mp e
  exact ⟨_,⟨i,f,fun k _=>h k⟩,⟨j,rfl,fun k _=>u k⟩⟩

theorem primero (p : 0<x) (h : Cabe b x) : Libre b x ↔ Primero b x := by
  constructor
  · exact fun l=>⟨p,h,fun _ q e v=>compara l q (une h v e)⟩
  intro r
  exact ⟨p,h 0,fun y q t g=>t.not_ge (r.2.2 y q g.clase (transmite h g))⟩

theorem cabe (h : Cambio b x) : Cabe (b+1) x :=
  acota (fun z r=>h.1.2 ⟨z,CodexBComponenteAbierta.lider h.2 r⟩)

theorem cima (h : Cambio b x) : Lider b (b+1) x := by
  obtain ⟨s,q⟩ := h.1.1
  obtain ⟨i,e,_⟩ := hasta q.2.2.1
  have w := mayor q.2.2.1
  have u := cabe h i
  rwa [show s=b+1 by omega] at q

theorem altura (h : Cambio b x) : Maximo (b+1) x :=
  ⟨cabe h,by obtain ⟨i,e,_⟩ := hasta (cima h).2.2.1;exact ⟨i,e⟩⟩

theorem frontera : Cambio b x ↔ Primero (b+1) x ∧ Maximo (b+1) x := by
  refine ⟨fun h=>⟨(primero h.2.1 (cabe h)).mp h.2,altura h⟩,?_⟩
  rintro ⟨a,h,j,e⟩
  have q := (primero a.1 h).mpr a
  have l := q.2.1
  have v := (admite q).1
  have m : x≤b := by
    have f := h 1
    rw [iterar,iterar] at f
    unfold T at f
    split at f <;> omega
  obtain ⟨z,r⟩ := cruza (x:=x) (i:=j) (b:=b) (by omega)
  exact ⟨⟨⟨z,CodexBComponenteAbierta.lider (q.desciende m (by omega)) r⟩,
    fun ⟨_,_,_,t,_⟩=>no_sale h t⟩,q⟩

theorem ultimo (a : Raices.Minimo m) (h : Repite m) : ∃ b, Cambio b m := by
  have f : ¬CodexBPermanencia.Permanece m :=
    fun r=>fuga.mpr (CodexBPermanencia.escapa r) h
  obtain ⟨y,e⟩ := (previo (cumple a)).mpr f
  have q : Admite y := by
    by_contra v
    rw [show L y=y from ite_eq_right v] at e
    exact v (e.symm ▸ cumple a)
  obtain ⟨b,w⟩ := Nat.exists_eq_succ_of_ne_zero
    (show CodexBCima.cima y≠0 by have := (es_cima q.1).1;omega)
  have t := retiro q w
  rw [e] at t
  exact ⟨_,t,(permanente a.1).mp a _ ((libre t.1).2.1.trans (Nat.le_succ b))⟩

theorem base (u : Vuelta n) (l : 2*n≤b) :
    Primero b (raiz b (2*n)) := by
  have f := en.mpr ⟨l,u⟩
  have g := (lados f).1
  exact (primero g.1 (acota (fun z e=>fuera f ⟨_,CodexBComponenteAbierta.lider g e⟩))).mp g

end CodexBFronteraCiclo

#print axioms CodexBFronteraCiclo.frontera
#print axioms CodexBFronteraCiclo.ultimo
#print axioms CodexBFronteraCiclo.base

