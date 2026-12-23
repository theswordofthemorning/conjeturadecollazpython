import CodexBUnTextoLibre

/- Codex B · Se elige el último lado del último encuentro. Llegar
   a un punto de unión por la otra rama alteraría el reloj de F. -/
namespace CodexBAjustaLaUltimaUve
open Salidas (iterar T sumar)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta corte inicia plazo)
open CodexBSeccionDeLaRed (ultimo biyeccion siguiente)
open CodexBResiduoDeLaUve (M eleva escala fecha mantiene salida)
open CodexBRelojDeMarcas (reloj todas avanza)
open CodexBTramosDeUves (total)
open CodexBUnTextoLibre (retro)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {w v y x d n m : ℕ}
set_option maxHeartbeats 1550000

noncomputable def bit (v : ℕ) := peso 1 (ultimo v)

theorem uno (v : ℕ) : bit v≤1 := Cota.tope _ _

theorem antes (p : viajero v) :
    peso (corte v-1) v+bit v=peso (corte v) v := by
  rw [bit,ultimo,←Cota.sumaPeso,Nat.sub_add_cancel (inicia p)]

theorem mueve (p : viajero v) (n : ℕ) :
    ultimo (eleva v n)=ultimo v+2^17*(3^(47-bit v)*n) := by
  let i := corte v-1
  have c : i+1=corte v := Nat.sub_add_cancel (inicia p)
  have g := (Cota.tope (corte v) v).trans (plazo v)
  have s : peso i v+(45-peso (corte v) v)+2=47-bit v := by
    have := antes p
    unfold i
    omega
  have h : escala v*n=2^i*(2*(3^(45-peso (corte v) v)*589824*n)) := by
    rw [escala,CodexBTraduceGanador.paso,show 2^corte v=2^i*2 by rw [←pow_succ,c]]
    ring
  rw [ultimo,fecha p,ultimo,eleva,h]
  change iterar i _ = iterar i _+_
  rw [(alzar _ _ _).1,←s,pow_add,pow_add]
  ring

theorem salida_fija (q : viajero v) :
    ∃ y, ∀ n, iterar 188 (y+2^(188+17)*n)=ultimo (eleva v n) ∧
      peso (188+1) (y+2^(188+17)*n)=47 := by
  have h := uno v
  obtain ⟨y,_,f,g⟩ := retro (CodexBAlcanzaCadaViajero.unidad q) 188 (47-bit v) (by omega)
  refine ⟨y,fun n=>?_⟩
  have a : iterar 188 (y+2^(188+17)*n)=ultimo (eleva v n) := by
    rw [pow_add,mul_assoc,(alzar _ _ _).1,f,g,mueve q,mul_left_comm]
  have b : peso 1 (ultimo (eleva v n))=bit v := by
    rw [mueve q,bit,show 2^17=2^1*2^16 by decide,mul_assoc,(alzar _ _ _).2]
  refine ⟨a,?_⟩
  rw [Cota.sumaPeso,a,b,pow_add,mul_assoc,(alzar _ _ _).2,g,Nat.sub_add_cancel (by omega)]

theorem reconoce (p : viajero w) (q : viajero v)
    (h : iterar n (punta w)=ultimo v) : ∃ d, sigue^[d] w=v ∧ reloj w d=n+1 := by
  have e : iterar (n+1) (ultimo w)=ultimo v := by
    rw [iterar,siguiente p,h]
  obtain ⟨d,a⟩ := (todas p (n+1)).mp ⟨v,q,e.symm⟩
  rw [←a,avanza p] at e
  exact ⟨d,(biyeccion (CodexBRedFuncional.mantiene p d).1 q).mp e,a⟩

end CodexBAjustaLaUltimaUve
#print axioms CodexBAjustaLaUltimaUve.mueve
#print axioms CodexBAjustaLaUltimaUve.salida_fija
#print axioms CodexBAjustaLaUltimaUve.reconoce
