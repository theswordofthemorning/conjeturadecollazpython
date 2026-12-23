import CodexBUmbralExacto

/- Codex B · En cada punto cubierto se elige una sola visita.
   Prioridad por fecha mínima, luego peso máximo y origen mínimo.
   El orden del empate concuerda con el de Permanencia a igual fecha. -/
namespace CodexBVisitaElegida
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero grande continua)
open scoped Classical
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {w v z x y i j d : ℕ}
set_option maxHeartbeats 1200000

def Cubierto (z : ℕ) := viajero z ∨ z%3≠0

structure Gana (w i z : ℕ) : Prop where
  origen : viajero w
  plazo : i<45
  llega : iterar i w=z
  fecha : ∀ a k, viajero a → iterar k a=z → i≤k
  alto : ∀ a, viajero a → iterar i a=z → peso i a≤peso i w
  bajo : ∀ a, viajero a → iterar i a=z → peso i a=peso i w → w≤a

theorem cero (p : viajero w) : Gana w 0 w := by
  refine ⟨p,by decide,by rw [iterar],fun _ _ _ _=>Nat.zero_le _,?_,?_⟩
  · intro a _ e
    rw [iterar] at e
    rw [e]
  intro a _ e _
  rw [iterar] at e
  rw [e]

theorem unico (p : Gana w i z) (q : Gana v j z) : w=v ∧ i=j := by
  have e := le_antisymm (p.fecha _ _ q.origen q.llega) (q.fecha _ _ p.origen p.llega)
  subst j
  have h := le_antisymm (p.alto _ q.origen q.llega) (q.alto _ p.origen p.llega)
  exact ⟨le_antisymm (p.bajo _ q.origen q.llega h) (q.bajo _ p.origen p.llega h.symm),rfl⟩

theorem cubre (p : Cubierto z) : ∃ w i, Gana w i z := by
  rcases p with h|h
  · exact ⟨z,0,cero h⟩
  obtain ⟨u,q,t,b,e⟩ := CodexBUmbralExacto.fechas.mpr (le_refl 45) z h
  have H : ∃ j, ∃ a, viajero a ∧ iterar j a=z := ⟨t,u,q,e⟩
  let i := Nat.find H
  have M : ∀ a k, viajero a → iterar k a=z → i≤k :=
    fun a k f g=>Nat.find_min' H ⟨a,f,g⟩
  obtain ⟨a,f,g⟩ := Nat.find_spec H
  have K : ∃ d, ∃ v, viajero v ∧ iterar i v=z ∧ i-peso i v=d :=
    ⟨_,a,f,g,rfl⟩
  let d := Nat.find K
  obtain ⟨c,r,l,s⟩ := Nat.find_spec K
  have L : ∃ v, viajero v ∧ iterar i v=z ∧ i-peso i v=d := ⟨c,r,l,s⟩
  let w := Nat.find L
  have J : viajero w ∧ iterar i w=z ∧ i-peso i w=d := Nat.find_spec L
  refine ⟨w,i,J.1,(M u t q e).trans_lt b,J.2.1,M,?_,?_⟩
  · intro v hv ev
    have m : d ≤ i-peso i v := Nat.find_min' K ⟨v,hv,ev,rfl⟩
    have := Cota.tope i v
    omega
  intro v hv ev sv
  exact Nat.find_min' L ⟨hv,ev,by rw [sv,J.2.2]⟩

theorem prefijo (p : Gana w (i+d) z) : Gana w i (iterar i w) := by
  have b := p.plazo
  refine ⟨p.origen,by omega,rfl,?_,?_,?_⟩
  · intro a k q g
    have := p.fecha a (k+d) q ((continua g d).trans p.llega)
    omega
  · intro a q g
    have e := p.alto a q ((continua g d).trans p.llega)
    rw [Cota.sumaPeso,Cota.sumaPeso,g] at e
    omega
  intro a q g r
  exact p.bajo a q ((continua g d).trans p.llega) (by rw [Cota.sumaPeso,Cota.sumaPeso,r,g])

theorem punto (p : viajero w) (i : ℕ) : Cubierto (iterar i w) := by
  cases i with
  | zero => rw [iterar];exact .inl p
  | succ i => exact .inr (CodexBUmbralDeVentanas.despues p (by omega))

end CodexBVisitaElegida
#print axioms CodexBVisitaElegida.cero
#print axioms CodexBVisitaElegida.unico
#print axioms CodexBVisitaElegida.cubre
#print axioms CodexBVisitaElegida.prefijo
#print axioms CodexBVisitaElegida.punto
