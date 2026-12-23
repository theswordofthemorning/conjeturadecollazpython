import CodexBEntradaPorCapa

/- Codex B · Desplazar un punto de encuentro dentro de su clase.
   Basta pagar por los impares que aún no se han utilizado. -/
namespace CodexBTraduceGanador
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis (viajero)
open CodexBVisitaElegida (Gana)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x z y D i j n : ℕ}
set_option maxHeartbeats 1250000

def paso (D i x : ℕ) := 2^i*(3^(D-peso i x)*589824)
def mueve (D i x n : ℕ) := x+paso D i x*n

theorem positivo (D i x : ℕ) : 0<paso D i x := by unfold paso;positivity

theorem mismo (D i x n : ℕ) : viajero (mueve D i x n) ↔ viajero x := by
  rw [mueve,paso,←mul_assoc,mul_assoc _ 589824 n]
  exact CodexBTrasladoDeLaVisita.mismo _ _ _

theorem avanza (h : peso i x≤D) (n : ℕ) :
    iterar i (mueve D i x n) = iterar i x+3^D*(589824*n) ∧
    peso i (mueve D i x n)=peso i x := by
  rw [mueve,paso,mul_assoc,mul_assoc,(alzar _ _ _).1,(alzar _ _ _).2,
    ←mul_assoc (3^peso i x),←pow_add,Nat.add_sub_of_le h]
  exact ⟨rfl,rfl⟩

theorem anterior (h : i≤D) (q : viajero y)
    (g : iterar i y=z+3^D*(589824*n)) :
    ∃ x, viajero x ∧ iterar i x=z ∧ y=mueve D i x n ∧ peso i y=peso i x := by
  have a := (Cota.tope i y).trans h
  let c := 3^(D-peso i y)*(589824*n)
  have b : 2^i*c≤y := by
    by_contra! t
    have e := CodexBResiduoTrazo.tamano t
    unfold c at e
    rw [g,←mul_assoc (3^peso i y),←pow_add,Nat.add_sub_of_le a] at e
    omega
  obtain ⟨x,f⟩ := Nat.exists_eq_add_of_le b
  rw [add_comm] at f
  have r : peso i y=peso i x := by rw [f];exact (alzar _ _ _).2
  have e : y=mueve D i x n := by rw [mueve,paso,←r,mul_assoc,mul_assoc];exact f
  rw [e,(avanza ((Cota.tope _ _).trans h) _).1] at g
  exact ⟨x,(mismo _ _ _ _).mp (e ▸ q),Nat.add_right_cancel g,e,r⟩

theorem ganador (g : Gana x i z) (l : i≤D) (n : ℕ) :
    Gana (mueve D i x n) i (z+3^D*(589824*n)) := by
  have b := avanza ((Cota.tope i x).trans l) n
  refine ⟨(mismo _ _ _ _).mpr g.origen,g.plazo,by rw [b.1,g.llega],?_,?_,?_⟩
  · intro y j q e
    by_contra! v
    obtain ⟨a,p,r,_⟩ := anterior (v.le.trans l) q e
    exact v.not_ge (g.fecha _ _ p r)
  · intro y q e
    obtain ⟨a,p,r,_,s⟩ := anterior l q e
    rw [s,b.2]
    exact g.alto _ p r
  intro y q e u
  obtain ⟨a,p,r,t,s⟩ := anterior l q e
  rw [s,b.2] at u
  rw [t,mueve,mueve,paso,paso,u]
  exact Nat.add_le_add_right (g.bajo _ p r u) _

end CodexBTraduceGanador
#print axioms CodexBTraduceGanador.mismo
#print axioms CodexBTraduceGanador.avanza
#print axioms CodexBTraduceGanador.anterior
#print axioms CodexBTraduceGanador.ganador
