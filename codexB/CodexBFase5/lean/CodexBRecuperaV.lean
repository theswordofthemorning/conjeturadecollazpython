import CodexBPiesPerdidos

/- Codex B · Dos árboles consecutivos en los récords de precio.
   No se pierde nada de la parte podada. A suficiente distancia
   se recupera en bloque hasta la parte que antes desaparecía. -/
namespace CodexBRecuperaV
open Salidas Reinicios CodexBArbolCima CodexBPoda CodexBPodaRecord
open CodexBPesoArbol CodexBRecordPrecio CodexBPrimerExceso CodexBOrdenV
open CodexBPerdidasV CodexBPiesPerdidos
variable {b c H x j i d n : ℕ}

def Conserva (b x : ℕ) := ∃ j, Entrada b j x

theorem alternativa (s : Zona b x) : Conserva b x ↔ ¬Falta b x := by
  constructor
  · rintro ⟨j,p⟩ ⟨i,f,r⟩
    obtain ⟨g,v⟩ := (entrada _ _ _).mp p
    exact r ((una g f) ▸ v)
  intro h
  obtain ⟨j,g⟩ := hasta s
  exact ⟨j,(entrada _ _ _).mpr ⟨g,of_not_not (fun f=>h ⟨_,g,f⟩)⟩⟩

theorem encaja (p : Conserva c (b+1)) (q : Conserva b x) : Conserva c x := by
  obtain ⟨i,u,r,t⟩ := p
  obtain ⟨j,v,s,l⟩ := q
  rcases t with rfl|a
  · rw [iterar] at r
    rw [←Nat.add_right_cancel r]
    exact ⟨j,v,s,l⟩
  rcases l with rfl|l
  · rw [iterar] at s
    exact s.symm ▸ (show Conserva c (b+1) from ⟨i,u,r,.inr a⟩)
  have z : Record (b+1) (0+i) := by rwa [zero_add]
  exact ⟨j+i,v,by rw [sumar,s,r],.inr
    (CodexBCabezaRecord.traslada (show iterar j x=iterar 0 (b+1) from s) l z)⟩

theorem escala (r : Llega c i x) (l : 2^620*x<c+1) : 2^i<3^peso i x := by
  have u := CodexBAlturaPrecio.cota r
  exact Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_lt_mul_of_pos_left l (by positivity : 0<2^i)).trans_le u)

theorem une (a : Llega b j x) (e : Entrada c d (b+1)) (h : 2^620*(b+1)<c+1) :
    Entrada c (j+d) x := by
  obtain ⟨g,f⟩ := (entrada c d (b+1)).mp e
  rw [entrada]
  refine ⟨sube a g,?_⟩
  induction j generalizing x with
  | zero =>
    have t : x=b+1 := a.1
    rwa [zero_add,t]
  | succ j ih =>
    rw [Nat.succ_add,Ligera]
    exact ⟨by rw [show j+d+1=j+1+d by omega];exact (escala (sube a g) ((Nat.mul_le_mul_left _ (tope (fin a))).trans_lt h)).le,
      ih (fin_mas a)⟩

theorem recupera (p : Conserva c (b+1)) (h : 2^620*(b+1)<c+1)
    (e : Zona b x) : Conserva c x := by
  obtain ⟨d,r⟩ := p
  obtain ⟨j,s⟩ := hasta e
  exact ⟨j+d,une s r h⟩

theorem pieza (g : Record x (i+d)) (p : 0<d) : Record (iterar i x) d :=
  ⟨p,fun k t=>(CodexBRecordCercano.salta i x k d).mp (g.2 _ (by omega))⟩

theorem desde (s : Llega b i x) (r : Record x j) (e : iterar j x=c+1)
    (h : b<c) : Conserva c (b+1) := by
  have v : i<j := by
    rcases lt_trichotomy i j with l|l|l
    · exact l
    · have := s.1;rw [l,e] at this;omega
    have := s.2 _ l
    omega
  obtain ⟨d,w⟩ := Nat.exists_eq_add_of_le v.le
  subst j
  have a := pieza r (by omega : 0<d)
  rw [sumar,s.1] at e
  rw [s.1] at a
  exact ⟨d,by omega,e,.inr a⟩

end CodexBRecuperaV

#print axioms CodexBRecuperaV.encaja
#print axioms CodexBRecuperaV.recupera
#print axioms CodexBRecuperaV.desde
