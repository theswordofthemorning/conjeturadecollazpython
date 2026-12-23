import CodexBEsquivaPunto

/- Codex B · Todos los que comparten clase, salvo una proporción
   que tiende a cero, visitan y en T si y sólo si y es periódico o
   es 4 u 8. En los dos últimos casos sólo faltan puntos pequeños. -/
namespace CodexBPuntoObligado
open Salidas CodexBIdentidad CodexBEsquivaPunto CodexBPositivoEstable
open CodexBClaseComun CodexBCasiEnClase CodexBMediaComun CodexBEntrada
open IgualdadIdentitaria Filter Topology
variable {x y z i : ℕ}

theorem adelante (h : hits y (T x)) : hits y x := by
  obtain ⟨d,t⟩ := h
  exact ⟨d+1,t⟩

theorem luego (h : hits y x) (t : hits z y) : hits z x := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,f⟩ := t
  exact ⟨i+j,by rw [sumar,e,f]⟩

theorem estable (y : ℕ) : Estable y (hits y) := by
  refine fun n k=>⟨adelante,?_⟩
  rintro ⟨_|i,e⟩
  · exact (k.ne (show n=y from e).symm).elim
  exact ⟨i,e⟩

theorem mismo (z x : ℕ) : Clase z (T x) ↔ Clase z x := by
  have a : Identicos x (T x) := QuinceMenos.adelante 1 x
  exact ⟨identicos_trans a,identicos_trans (identicos_symm a)⟩

theorem excluidos (y : ℕ) : Estable y (Evita y) := by
  intro n t
  rw [Evita,Evita,mismo,estable _ n t]

theorem masa (v : 0<y) (h : ¬Periodico y) (a : y≠4) (b : y≠8) :
    ∃ p, Comun (Evita y) p ∧ 0<p := by
  obtain ⟨p,g⟩ := densidad (excluidos y)
  obtain ⟨t,l,_,r,e⟩ := testigo v h a b
  exact ⟨p,g,positiva (excluidos y) g ⟨t,l,r,e⟩⟩

def Dentro (x : ℕ) := x=1 ∨ x=2 ∨ x=4

theorem ocho (t : Dentro (iterar i x)) : Dentro x ∨ hits 8 x := by
  induction i generalizing x with
  | zero => exact .inl t
  | succ i ih =>
    rcases ih (x:=T x) t with a|a
    · by_cases u : x=8
      · exact .inr ⟨0,u⟩
      left
      unfold Dentro T at *
      split at a <;> omega
    exact .inr (adelante a)

theorem entra (u : 4<x) (h : Identicos x 1) : hits 8 x ∧ hits 4 x := by
  obtain ⟨d,e⟩ := llega CodexBCancelarTotal.uno h
  have s := (ocho (i:=d) (x:=x) (.inl e)).resolve_left (by unfold Dentro;omega)
  exact ⟨s,luego s ⟨1,rfl⟩⟩

theorem pasa (h : Periodico y ∨ y=4 ∨ y=8) (u : 4<x) (t : Clase y x) : hits y x := by
  rcases h with h|rfl|rfl
  · exact llega h t
  · exact (entra u (identicos_trans t ((shortcut _ _).mpr ⟨2,0,rfl⟩))).2
  exact (entra u (identicos_trans t ((shortcut _ _).mpr ⟨3,0,rfl⟩))).1

theorem todos (v : 0<y) : Casi y (hits y) ↔ Periodico y ∨ y=4 ∨ y=8 := by
  constructor
  · intro t
    by_contra! h
    obtain ⟨b,l,_,r,e⟩ := testigo v h.1 h.2.1 h.2.2
    exact (cero (excluidos y)).mp t ⟨b,l,r,e⟩
  intro t
  apply CodexBDensidadCero.menor (eventualmente (eventually_gt_atTop 4))
  exact fun _ h u=>h.2 (pasa t u h.1)

theorem dos : Periodico 2 := ⟨1,rfl⟩

theorem cuatro : ¬Periodico 4 := fun v=>by
  have : (4:ℕ)=1 := inyectivo v CodexBCancelarTotal.uno rfl
  omega

theorem fuera : ¬Periodico 8 := fun v=>cuatro (despues v 1)

end CodexBPuntoObligado
#print axioms CodexBPuntoObligado.masa
#print axioms CodexBPuntoObligado.entra
#print axioms CodexBPuntoObligado.pasa
#print axioms CodexBPuntoObligado.todos
#print axioms CodexBPuntoObligado.fuera
