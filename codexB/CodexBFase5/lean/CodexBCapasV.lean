import CodexBRecuperaV

/- Codex B · Sobre un mismo camino de récords, el árbol físico y
   el que resiste el traslado tienen la misma unión. Crece sin cota
   el número de nombres que faltan en cada árbol podado nuevo. -/
namespace CodexBCapasV
open Salidas Reinicios IgualdadIdentitaria CodexBIdentidad CodexBEntrada
open CodexBDesfaseV CodexBPrimerExceso CodexBArbolCima CodexBRecordPrecio
open CodexBPerdidasV CodexBPiesPerdidos CodexBRecuperaV CodexBPodaRecord
open CodexBFila CodexBCima Finset
variable {x y b c i j h : ℕ}

def Marca (x b : ℕ) := ∃ j, Record x j ∧ iterar j x=b+1

theorem conserva (p : 0<x) (t : Marca x b) : Conserva b x := by
  obtain ⟨j,r,e⟩ := t
  exact ⟨j,p,e,.inr r⟩

theorem zona (a : Conserva b y) : Zona b y := by
  obtain ⟨_,t⟩ := a
  exact fin ((entrada _ _ _).mp t).1

theorem continuidad (q : Zona b x) (v : Marca x c) (l : b<c) :
    Conserva c (b+1) := by
  obtain ⟨i,t⟩ := hasta q
  obtain ⟨j,g,e⟩ := v
  exact CodexBRecuperaV.desde t g e l

theorem altas (p : 0<x) (g : ¬Repite x) (B : ℕ) : ∃ b≥B, Marca x b := by
  obtain ⟨j,r,l⟩ := arbitraria p g B
  exact ⟨iterar j x-1,by omega,j,r.1,by omega⟩

theorem limite (p : 0<x) (g : ¬Repite x) :
    Identicos x y ↔ ∃ B, ∀ b≥B, Marca x b → Conserva b y := by
  constructor
  · intro h
    obtain ⟨i,j,e⟩ := (shortcut y x).mp (identicos_symm h)
    obtain ⟨b,l,r⟩ := altas p g (2^i*y+2^j*x)
    have a := zona (conserva p r)
    have f := CodexBMarcasComunes.despues e (by omega) (by omega) a
    refine ⟨2^620*(b+1)+b,?_⟩
    intro c t v
    have := Nat.le_mul_of_pos_left (b+1) (by positivity : 0<2^620)
    exact recupera (continuidad a v (by omega)) (by omega) f
  rintro ⟨B,h⟩
  obtain ⟨b,l,r⟩ := altas p g B
  obtain ⟨i,u,_⟩ := hasta (zona (conserva p r))
  obtain ⟨j,v,_⟩ := hasta (zona (h b l r))
  exact (shortcut x y).mpr ⟨i,j,u.trans v.symm⟩

theorem pierden (p : 0<x) :
    ∃ A, 0<A ∧ ∀ b h, Zona b x → A*128^h≤b+1 →
      ∃ S : Finset ℕ, 4^h≤S.card ∧
        ∀ z∈S, Admite z ∧ Falta b z ∧ Falta b (cima z) := by
  obtain ⟨A,a,q,w⟩ := fijo p
  refine ⟨A,q,?_⟩
  intro b h t l
  obtain ⟨_,U,f,e,_,g,v⟩ := dos (w b h t l)
  exact ⟨U,e.symm ▸ f,fun z m=>⟨(v z m).1,(v z m).2.2,(g _ (v z m).2.1).2⟩⟩

theorem capas (p : 0<x) :
    ∃ A, 0<A ∧ ∀ b c h, Zona b x → Marca x c → A*128^h≤b+1 →
      2^620*(b+1)<c+1 →
      (∀ z, Zona b z → Conserva c z) ∧
      ∃ S : Finset ℕ, 4^h≤S.card ∧
        ∀ z∈S, Admite z ∧ Falta c z ∧ Falta c (cima z) ∧ ¬Zona b z ∧ ¬Zona b (cima z) := by
  obtain ⟨A,q,w⟩ := pierden p
  refine ⟨A,q,?_⟩
  intro b c h t v l j
  have u := Nat.le_mul_of_pos_left (b+1) (by positivity : 0<2^620)
  have f : ∀ z, Zona b z → Conserva c z := fun _ r=>recupera (continuidad t v (by omega)) j r
  have a (y : ℕ) (m : Falta c y) : ¬Zona b y :=
    fun e=>(alternativa (zona (f _ e))).mp (f _ e) m
  obtain ⟨S,k,r⟩ := w c h (zona (conserva p v)) (by omega)
  refine ⟨f,S,k,?_⟩
  intro z e
  obtain ⟨d,r,t⟩ := r _ e
  exact ⟨d,r,t,a z r,a _ t⟩

end CodexBCapasV

#print axioms CodexBCapasV.limite
#print axioms CodexBCapasV.pierden
#print axioms CodexBCapasV.capas
