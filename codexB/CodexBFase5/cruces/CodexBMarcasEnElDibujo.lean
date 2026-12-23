import CodexBPeriodoDeDosCortes

/- Codex B · R177. Las distancias se miden ahora en enlaces
   del mapa de V. Entra una sola cantidad calculada en cada
   prefijo del dibujo, sin pedir igualdad de etiquetas. -/
namespace CodexBMarcasEnElDibujo
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (punta sigue)
open CodexBRedFuncional (mantiene)
open CodexBRelojDeMarcas (reloj cotas)
open CodexBTramosDeUves (Trazo relojes union)
open CodexBDenominadorDelDibujo (coste dibujo)
open CodexBIndicioEnDosFechas (Ligera minima)
open CodexBCortesLigeros (al_final)
open CodexBPeriodoDeDosCortes (Proximas acotada)
open CodexBBajarUnaUve (positiva)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {w v n b d K : ℕ}
set_option maxHeartbeats 1550000

def Marca (w b : ℕ) := Ligera (punta w) (reloj w b)
def Pares (w d : ℕ) := ∀ N, ∃ b, N<b ∧ Marca w b ∧ Marca w (b+d)
def Cerca (w K : ℕ) := ∀ N, ∃ b d, N<b ∧ 0<d ∧ d≤K ∧ Marca w b ∧ Marca w (b+d)

theorem solo_dibujo (p : viajero w) (q : viajero v) (h : Trazo w v b) :
    Marca w b ↔ Marca v b := by
  change 2*(reloj w b+1)^2*coste w b<2^reloj w b ↔ 2*(reloj v b+1)^2*coste v b<2^reloj v b
  rw [(relojes p q h).1,dibujo p q h]

theorem traduce (p : viajero w) (b : ℕ) :
    iterar (reloj w b) (punta w)=punta w ↔ sigue^[b] w=w := by
  rw [union p b]
  exact ⟨CodexBResiduoDeLaUve.inyectiva (mantiene p b).1 p,fun e=>by rw [e]⟩

theorem reales (p : viajero w) (t : Cerca w K) : Proximas (punta w) (45*K) := by
  intro N
  obtain ⟨i,h,l,g,u,a,b⟩ := t N
  have m := cotas (mantiene p i).1 h
  rw [Marca,CodexBVueltaDeUves.suma] at b
  exact ⟨reloj w i,reloj (sigue^[i] w) h,l.trans_le (cotas p i).1,by omega,by omega,a,b⟩

theorem reconoce (p : viajero w) (t : Cerca w K) :
    ∃ N, ∀ b, N<b → (Marca w b ↔ sigue^[b] w=w) := by
  obtain ⟨N,f⟩ := al_final (positiva p) (acotada (positiva p) (reales p t))
  exact ⟨N,fun b l=>(f _ (l.trans_le (cotas p b).1)).trans (traduce p _)⟩

theorem necesarias (p : viajero w) (l : 0<d) (e : sigue^[d] w=w) : Pares w d := by
  intro N
  let b := (N+11)*d
  have t : N+11≤b := Nat.le_mul_of_pos_right _ l
  have h : Function.IsPeriodicPt sigue d w := e
  have f : sigue^[b] w=w := h.const_mul (N+11)
  exact ⟨b,by omega,minima ((show 11≤b by omega).trans (cotas p _).1) ((traduce p _).mpr f),
    minima ((show 11≤b+d by omega).trans (cotas p _).1)
    ((traduce p _).mpr (by rw [Function.iterate_add_apply,e,f]))⟩

theorem cerca (l : 0<d) (u : d≤K) (t : Pares w d) : Cerca w K := by
  intro N
  obtain ⟨b,a,r⟩ := t N
  exact ⟨b,d,a,l,u,r⟩

theorem identifica (p : viajero w) (t : Cerca w K) :
    ∃ N, ∀ b d, N<b → Marca w b → Marca w (b+d) → sigue^[d] w=w := by
  obtain ⟨N,f⟩ := reconoce p t
  refine ⟨N,fun b d l a u=>?_⟩
  have h := (f _ (by omega : N<b+d)).mp u
  rwa [add_comm,Function.iterate_add_apply,(f _ l).mp a] at h

theorem periodo (p : viajero w) (l : 0<d) : Pares w d ↔ sigue^[d] w=w := by
  refine ⟨fun t=>?_,necesarias p l⟩
  obtain ⟨N,f⟩ := identifica p (cerca l le_rfl t)
  obtain ⟨b,u,a,h⟩ := t N
  exact f b d u a h

theorem acotados (p : viajero w) : Cerca w K ↔ ∃ d, 0<d ∧ d≤K ∧ sigue^[d] w=w := by
  constructor
  · intro t
    obtain ⟨N,f⟩ := identifica p t
    obtain ⟨b,d,r,l,u,a,h⟩ := t N
    exact ⟨d,l,u,f _ _ r a h⟩
  rintro ⟨d,l,u,e⟩
  exact cerca l u (necesarias p l e)

end CodexBMarcasEnElDibujo
#print axioms CodexBMarcasEnElDibujo.solo_dibujo
#print axioms CodexBMarcasEnElDibujo.traduce
#print axioms CodexBMarcasEnElDibujo.reales
#print axioms CodexBMarcasEnElDibujo.reconoce
#print axioms CodexBMarcasEnElDibujo.necesarias
#print axioms CodexBMarcasEnElDibujo.identifica
#print axioms CodexBMarcasEnElDibujo.periodo
#print axioms CodexBMarcasEnElDibujo.acotados
