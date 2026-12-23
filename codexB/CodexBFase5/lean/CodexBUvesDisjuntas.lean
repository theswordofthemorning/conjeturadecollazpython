import CodexBUveReal

/- Codex B · Se pueden usar ventanas disjuntas de V clásicas.
   El par estable deja una V en cada una y mantiene el desfase
   exacto de los dos relojes clásicos en todas ellas. -/
namespace CodexBUvesDisjuntas
open Salidas Reinicios CodexBVertice IgualdadIdentitaria CodexBIdentidad
open CodexBFranja CodexBParejaFranja CodexBUveReal CodexBEntrada
variable {m v P N : ℕ}

def Uve (N P : ℕ) := N≤P ∧ P<2*N ∧ EsV (2*P)
def Juntos (N m v : ℕ) := ∃ P, Uve N P ∧ Fisico P m ∧ Precio P v

theorem reloj (h : Par m v) :
    ∃ A D B, ∀ N≥B, ∃ P, Uve N P ∧ Fisico P m ∧ Precio P v ∧ owner P=m ∧
      ∃ t, camino (A+t) m=impar (2*P) ∧ camino (D+t) v=impar (2*P) ∧
        camino (A+t+1) m=2*P ∧ camino (D+t+1) v=2*P ∧
        camino (A+t+2) m=P ∧ camino (D+t+2) v=P := by
  obtain ⟨a,d,e⟩ := (shortcut _ _).mp h.2.2
  have f := CodexBPermanentePrecio.escapa h.2.1
  obtain ⟨B,w⟩ := CodexBFranjaRecord.escala h.2.1.1 (fuga.mpr f)
  refine ⟨a+peso a m,d+peso d v,B+2^a*m+2^d*v,?_⟩
  intro N l
  obtain ⟨j,r,q,u⟩ := w N (by omega)
  obtain ⟨s,t,z,g,i,b,y,k⟩ := CodexBUveReal.salida h e r rfl (by omega)
  refine ⟨_,⟨q.le,by omega,g⟩,s,t,z,i,?_⟩
  have h1 (t : ℕ) : camino (a+peso a m+t) m=camino t (iterar d v) := by
    rw [camino_suma,atajo,e]
  have h2 (t : ℕ) : camino (d+peso d v+t) v=camino t (iterar d v) := by
    rw [camino_suma,atajo]
  rw [add_assoc (a+peso a m) i 1,add_assoc (d+peso d v) i 1,
    add_assoc (a+peso a m) i 2,add_assoc (d+peso d v) i 2]
  simp only [h1,h2]
  exact ⟨b,b,y,y,k,k⟩

theorem todas (h : Par m v) : ∃ B, ∀ N≥B, Juntos N m v := by
  obtain ⟨_,_,B,f⟩ := reloj h
  refine ⟨B,?_⟩
  intro N l
  obtain ⟨P,u,g,r,_⟩ := f N l
  exact ⟨P,u,g,r⟩

theorem muchas (a : ∀ B, ∃ N≥B, Juntos N m v) : Par m v := by
  have f : CodexBPermanencia.Permanece m := by
    intro b p
    obtain ⟨N,t,P,u,g,_⟩ := a (b+1)
    have := u.1
    exact CodexBPrimerExceso.activo ⟨P,g⟩ p (by omega)
  obtain ⟨_,_,_,_,q,y⟩ := a 0
  refine ⟨CodexBPermanencia.minimo f,?_,identificados q y⟩
  obtain ⟨i,h⟩ := y
  refine ⟨h.1.1.1,?_⟩
  rintro j ⟨z,d,p,e,w⟩
  obtain ⟨N,l,P,u,_,n,g⟩ := a (CodexBPrecioEnCima.limite v d j+1)
  have b := CodexBPrecioEnCima.acota g p e w
  have := u.1
  omega

theorem estable (m v : ℕ) : ∃ B, ∀ N≥B, Juntos N m v ↔ Par m v := by
  by_cases q : Par m v
  · obtain ⟨B,f⟩ := todas q
    exact ⟨B,fun _ l=>⟨fun _=>q,fun _=>f _ l⟩⟩
  have w := mt (muchas (m:=m) (v:=v)) q
  push Not at w
  obtain ⟨B,h⟩ := w
  exact ⟨B,fun N l=>iff_of_false (h N l) q⟩

theorem disjuntas {P Q a b : ℕ} (u : Uve (2^a) P) (v : Uve (2^b) Q) (l : a<b) :
    2*P<2*Q := by
  have f := Nat.pow_le_pow_right (by decide : 0<2) l
  rw [pow_succ'] at f
  have := u.2.1
  have := v.1
  omega

end CodexBUvesDisjuntas

#print axioms CodexBUvesDisjuntas.reloj
#print axioms CodexBUvesDisjuntas.muchas
#print axioms CodexBUvesDisjuntas.estable
#print axioms CodexBUvesDisjuntas.disjuntas
