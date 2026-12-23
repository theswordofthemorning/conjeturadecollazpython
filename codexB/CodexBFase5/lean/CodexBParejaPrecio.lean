import CodexBCribaPrecio

/- Codex B · Se conserva un único testigo por x aceptado en un
   nivel. El nombre físico que lo acompaña sólo puede descender
   mientras x siga en la lista por precio. -/
namespace CodexBParejaPrecio
open Salidas CodexBComponente CodexBComponenteAbierta CodexBListaCompleta
open CodexBRecordFinito CodexBRecordPrecio CodexBCabezaRecord CodexBPrimerExceso
open CodexBFranja CodexBParejaFranja CodexBPermanentePrecio CodexBVertice
open IgualdadIdentitaria
variable {x N M j m v a d : ℕ}

def fecha (N x : ℕ) := if h : Acepta N x then Nat.find h.2.2 else 0
def sitio (N x : ℕ) := iterar (fecha N x) x
def socio (N x : ℕ) := if Acepta N x then raiz (sitio N x-1) x else x

theorem cruce (h : Acepta N x) : Cruce x N (fecha N x) ∧ Dirige x (fecha N x) := by
  rw [fecha,dite_eq_left h]
  exact Nat.find_spec h.2.2

theorem alto (h : Acepta N x) : N<sitio N x :=
  (limites h.1 h.2.1 (cruce h).1 rfl).1

theorem raiz_fisica (h : Acepta N x) :
    Libre (sitio N x-1) (socio N x) ∧ Une (sitio N x-1) (socio N x) x := by
  have t := alto h
  have l := h.2.1
  rw [socio,ite_eq_left h]
  exact datos h.1 (by omega)

theorem lectura (h : Acepta N x) :
    EsV (2*sitio N x) ∧ Fisico (sitio N x) (socio N x) ∧ Precio (sitio N x) x := by
  have u := alto h
  have t := estricto (cruce h).1 h.2.1
  have g := CodexBReencuentroV.marca h.1 t
  have v := llega h.1 t (b:=sitio N x-1) (by change sitio N x=_;omega)
  have f := CodexBArbolCima.fin v
  unfold CodexBArbolCima.Zona at f
  rw [Nat.sub_add_cancel (by omega : 1≤sitio N x)] at f
  obtain ⟨p,e⟩ := raiz_fisica h
  exact ⟨by unfold EsV sitio;omega,CodexBComponenteAbierta.lider p (salida e.sim f),
    _,(cruce h).2⟩

theorem cotas (p : 0<x) : 0<socio N x ∧ socio N x≤x := by
  by_cases h : Acepta N x
  · obtain ⟨f,g⟩ := raiz_fisica h
    exact ⟨f.1,compara f p g⟩
  simp [socio,h,p]

theorem sube (h : Acepta N x) (g : Acepta M x) (l : N≤M) :
    sitio N x≤sitio M x := by
  have t := turno (cruce h).1 (cruce g).1 l
  rcases t.eq_or_lt with f|f
  · rw [sitio,sitio,f]
  exact (supera g.1 f.le ((estricto (cruce g).1 g.2.1).2 _ f)).le

theorem baja (h : Acepta N x) (g : Acepta M x) (l : N≤M) :
    socio M x≤socio N x := by
  have e := sube h g l
  have a := alto h
  have w := h.2.1
  rw [socio,ite_eq_left g,socio,ite_eq_left h]
  exact CodexBListaCompleta.decrece h.1 (by omega) (by omega)

theorem fija (h : Acepta N v) (p : Raices.Minimo m) (e : Une N m v) :
    socio N v=m := by
  obtain ⟨f,q⟩ := raiz_fisica h
  have t := alto h
  have l := e.lados.1
  exact CodexBListaCompleta.unico f ((permanente p.1).mp p _ (by omega))
    (q.trans (e.sim.abre (by omega)))

theorem par_desde (g : Par m v) (e : iterar a m=iterar d v)
    (l : max v (max (2^a*m) (2^d*v))≤N) : Acepta N v ∧ socio N v=m := by
  have h := siempre g.2.1 (show v≤N by omega)
  have q := (ruta m a).abre (show 2^a*m≤N by omega)
  rw [e] at q
  exact ⟨h,fija h g.1 ⟨_,q,(ruta v d).abre (by omega)⟩⟩

theorem par_iff (m v : ℕ) : Par m v ↔ ∃ A, ∀ N≥A, Acepta N v ∧ socio N v=m := by
  constructor
  · intro g
    obtain ⟨i,j,e⟩ := (CodexBIdentidad.shortcut _ _).mp g.2.2
    exact ⟨_,fun _ l=>par_desde g e l⟩
  rintro ⟨A,h⟩
  have f : Permanente v := perpetua (fun B p=>
    CodexBCabezaRecord.decrece (h (A+B) (by omega)).1 p (by omega))
  obtain ⟨z,p,t,_⟩ := Raices.existe f.1
  obtain ⟨i,j,q⟩ := (CodexBIdentidad.shortcut _ _).mp (identicos_symm t)
  let K := max v (max (2^i*z) (2^j*v))
  have a : Par z v := ⟨p,f,identicos_symm t⟩
  have u := (par_desde a q (show K≤A+K by omega)).2
  rw [(h _ (by omega : A≤A+K)).2] at u
  exact u.symm ▸ a

end CodexBParejaPrecio

#print axioms CodexBParejaPrecio.lectura
#print axioms CodexBParejaPrecio.baja
#print axioms CodexBParejaPrecio.par_desde
#print axioms CodexBParejaPrecio.par_iff

