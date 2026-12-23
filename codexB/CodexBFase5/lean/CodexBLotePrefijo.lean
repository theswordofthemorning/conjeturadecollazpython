import CodexBPatronCoste

/- Codex B · Transporte de un conjunto de cimas por un prefijo.
   Todos los nombres trasladados vuelven a aparecer con el mismo
   reloj y el mismo peso dentro de una progresión prescrita. -/
namespace CodexBLotePrefijo
open Salidas Reinicios CodexBArbolCima CodexBPrecioPrefijo CodexBEntradasFijas
open CodexBPatronPrefijo CodexBPatronCoste CodexBRecuperaV CodexBPiesPerdidos
open Finset
variable {a A J K L I b j w x h k d y : ℕ} {Q : ℕ → Prop}

def Lista (a J K b j w h : ℕ) (Q : ℕ → Prop) := ∃ U : Finset ℕ, 4^h≤U.card ∧
  ∀ z∈U, Copia a J K z ∧ Llega b j z ∧ peso j z=w ∧ Q z

theorem extiende (g : Copia a J K A) (l : J≤I) (e : Copia A I K x) : Copia a J K x := by
  obtain ⟨u,rfl⟩ := g
  obtain ⟨v,rfl⟩ := e
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨u+2^i*v,by rw [pow_add];ring⟩

theorem antepone (p : 0<A) (l : Lote x (iterar I A) (peso I A+K) k d h)
    (m : Antes A I (coste (I+j) (peso I A+w)))
    (f : ∀ z, CodexBTroncoPar.Entra x k d z → Llega b j z ∧ peso j z=w ∧ Q z)
    (s : (Q=Conserva b) ∨ (Q=Falta b)) :
    Lista A I K b (I+j) (peso I A+w) h Q := by
  classical
  obtain ⟨S,u,t⟩ := l
  have g (z : ℕ) (v : z∈S) : ∃ y, iterar I y=z ∧ Copia A I K y ∧
      Llega b (I+j) y ∧ peso (I+j) y=peso I A+w ∧ Q y := by
    obtain ⟨e,i,rfl⟩ := t z v
    obtain ⟨a,c,r⟩ := f _ e
    obtain ⟨b,g⟩ := prefijo A I K i
    have w : Antes (A+2^I*3^K*i) I (coste (I+j) (peso I A+w)) := by
      intro n l
      rw [g n l.le]
      exact m n l
    obtain ⟨h,f,k,z⟩ := pega (Nat.add_pos_left p _) b (g I le_rfl) a c w
    refine ⟨_,b,⟨i,rfl⟩,h,f,?_⟩
    rcases s with rfl|rfl
    · exact k r
    exact z r
  choose! y e using g
  refine ⟨S.image y,?_,?_⟩
  · rw [card_image_of_injOn]
    · exact u
    intro q l r j s
    exact (e q l).1.symm.trans ((congrArg (iterar I) s).trans (e r j).1)
  intro z g
  obtain ⟨r,q,rfl⟩ := mem_image.mp g
  exact (e _ q).2

theorem hereda (g : Lista A I K b j w h Q) (t : Copia a J K A) (l : J≤I) :
    Lista a J K b j w h Q := by
  obtain ⟨U,r,f⟩ := g
  exact ⟨U,r,fun z v=>⟨extiende t l (f z v).1,(f z v).2⟩⟩

end CodexBLotePrefijo

#print axioms CodexBLotePrefijo.antepone
#print axioms CodexBLotePrefijo.hereda

