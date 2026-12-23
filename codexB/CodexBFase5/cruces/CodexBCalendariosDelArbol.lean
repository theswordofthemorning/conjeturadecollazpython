import CodexBSeisCalendarios
import CodexBCincoFechasDeAjuste

/- Codex B · Al fijar b bits más, aparecen exactamente b+6
   calendarios de cobertura en el árbol. Los tritos y el factor
   suplementario no aumentan el número de calendarios. -/
namespace CodexBCalendariosDelArbol
open Reinicios (peso)
open CodexBSemillaDeProgresion (B)
open CodexBEncuentroDieciseis (viajero)
open CodexBCopiaSimultanea (D alza)
open CodexBCincoFechasDeAjuste (reducido prolonga baja minimo)
open CodexBSeisCalendarios (calendario completo)
attribute [local irreducible] Salidas.T Salidas.iterar peso QuinceMenos.pendientes
variable {p h q b x y : ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def clase (b h q a : ℕ) := viajero a ∧ a<B (16+b) (2+h) q
def pesos (b h q : ℕ) := {t : ℕ | ∃ a, clase b h q a ∧ peso (16+b) a=t}

theorem testigos (m : 11≤p) (l : p≤16) :
    ∃ a, viajero a ∧ a<589824 ∧ peso 16 a=p := by
  interval_cases p
  · exact ⟨91,by unfold viajero;decide +kernel⟩
  · exact ⟨27,by unfold viajero;decide +kernel⟩
  · exact ⟨639,by unfold viajero;decide +kernel⟩
  · exact ⟨871,by unfold viajero;decide +kernel⟩
  · exact ⟨12135,by unfold viajero;decide +kernel⟩
  · exact ⟨65535,by unfold viajero;decide +kernel⟩

theorem intervalo (l : 0<q) (b h : ℕ) : pesos b h q=Set.Icc 11 (16+b) := by
  ext p
  constructor
  · rintro ⟨a,⟨u,_⟩,rfl⟩
    exact ⟨minimo u b,CodexBTrazo.cota _ _⟩
  rintro ⟨m,n⟩
  obtain ⟨a,p₁,p₂,p₃⟩ := testigos (by omega : 11≤min p 16) (min_le_right _ _)
  obtain ⟨u,t,e⟩ := prolonga a 0 0 (by omega : p-min p 16≤b)
  obtain ⟨v,w⟩ := baja p₁ (by simpa [reducido] using p₂ : reducido a 0 0) t
  refine ⟨_,⟨v,?_⟩,?_⟩
  · have a₁ : 589824*(2^b*3^0)<B (16+b) (2+h) q+1 := by
      rw [show B (16+b) (2+h) q=589824*(2^b*3^0)*(3^h*q) by
        unfold B;rw [pow_add,pow_add];ring]
      exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ (by positivity))
    unfold reducido at w
    rw [zero_add] at w
    omega
  change peso (16+b) _=peso 16 a+(p-min p 16) at e
  rw [e,p₃];omega

theorem cantidad (l : 0<q) (b h : ℕ) : (pesos b h q).ncard=b+6 := by
  rw [intervalo l,←Finset.coe_Icc,Set.ncard_coe_finset,Nat.card_Icc];omega

theorem distingue (l : 0<q) (o : Nat.Coprime 2 q) (c : Nat.Coprime 3 q)
    (f : clase b h q x) (g : clase b h q y) :
    (∀ K, 0<K → ∀ L, calendario (16+b) (2+h) q x K L ↔
      calendario (16+b) (2+h) q y K L) ↔ peso (16+b) x=peso (16+b) y :=
  completo l o c f.2 g.2

end CodexBCalendariosDelArbol
#print axioms CodexBCalendariosDelArbol.testigos
#print axioms CodexBCalendariosDelArbol.intervalo
#print axioms CodexBCalendariosDelArbol.cantidad
#print axioms CodexBCalendariosDelArbol.distingue
