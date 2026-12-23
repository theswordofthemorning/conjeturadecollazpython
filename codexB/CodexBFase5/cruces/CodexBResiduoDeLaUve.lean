import CodexBTraduceGanador

/- Codex B · El punto de unión determina al viajero que entrega
   la rama. Un solo resto codifica la fecha, la cita y ambos pesos. -/
namespace CodexBResiduoDeLaUve
open Salidas (iterar T)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBVisitaElegida (Gana unico)
open CodexBUnaSalida (corte cita sigue punta inicia plazo enlaza relevo dentro)
open CodexBTraduceGanador
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {w x y i j n D : ℕ}
set_option maxHeartbeats 1700000

def M := 3^45*589824
noncomputable def escala (w : ℕ) := paso 45 (corte w) w
noncomputable def uve (w : ℕ) := punta w%M
noncomputable def eleva (w n : ℕ) := w+escala w*n

theorem inyectiva (p : viajero x) (q : viajero y) (e : punta x=punta y) : x=y := by
  have b : sigue y=sigue x := by rw [sigue,sigue,e]
  exact CodexBEntradaPorCapa.cita_unica ⟨p,rfl⟩ ⟨q,b⟩ (by rw [cita,cita,e])

theorem mantiene (p : viajero w) (n : ℕ) : viajero (eleva w n) := (mismo _ _ _ _).mpr p

theorem una (l : i≤D) (e : mueve D i x n=mueve D i y n) : x=y := by
  have f : peso i x=peso i y := by
    rw [←(avanza ((Cota.tope i x).trans l) n).2,e,(avanza ((Cota.tope _ _).trans l) _).2]
  rw [mueve,mueve,paso,paso,f] at e
  exact Nat.add_right_cancel e

theorem fecha (p : viajero w) (n : ℕ) : corte (eleva w n)=corte w := by
  let i := corte w-1
  have b : i+1=corte w := Nat.sub_add_cancel (inicia p)
  have a : i<45 := by have := plazo w;omega
  have s : peso (corte w) w=peso i w+peso 1 (iterar i w) := by rw [←b,Cota.sumaPeso]
  let D := 45-peso 1 (iterar i w)
  have t : i≤D := by unfold D;have := Cota.tope 1 (iterar i w);omega
  have u : eleva w n=mueve D i w (2*n) := by
    rw [eleva,escala,mueve,paso,paso,show 45-peso (corte w) w=D-peso i w by unfold D;omega,
      ←b,pow_succ]
    ring
  have h : i<corte (eleva w n) := by
    have g := ganador (CodexBSeccionDeLaRed.final p) t (2*n)
    rw [u]
    exact CodexBUnaSalida.anterior g
  have v := ganador (relevo p) ((enlaza p).2.1.trans (plazo w)) n
  have l : ¬corte w<corte (eleva w n) := by
    intro r
    have f := dentro.mpr r
    change Gana (eleva w n) _ (iterar (corte w) (mueve 45 (corte w) w n)) at f
    rw [(avanza ((Cota.tope _ w).trans (plazo w)) _).1] at f
    obtain ⟨g,c⟩ := unico f v
    rw [←c] at g
    have z := una (plazo w) g
    have := (enlaza p).2.2.1
    rw [←z] at this
    omega
  omega

theorem salida (p : viajero w) (n : ℕ) :
    punta (eleva w n)=punta w+M*n ∧
    peso (corte (eleva w n)) (eleva w n)=peso (corte w) w ∧
    sigue (eleva w n)=mueve 45 (cita w) (sigue w) n ∧
    cita (eleva w n)=cita w ∧
    peso (cita (eleva w n)) (sigue (eleva w n))=peso (cita w) (sigue w) := by
  have a := avanza ((Cota.tope _ w).trans (plazo w)) n
  have b : punta (eleva w n)=punta w+M*n := by
    rw [punta,fecha p,M,mul_assoc]
    exact a.1
  have t := (enlaza p).2.1.trans (plazo w)
  have g := ganador (relevo p) t n
  have r := relevo (mantiene p n)
  rw [b,M,mul_assoc] at r
  obtain ⟨u,v⟩ := unico r g
  refine ⟨b,by rw [fecha p];exact a.2,u,v,?_⟩
  rw [v,u]
  exact (avanza ((Cota.tope _ _).trans t) n).2

theorem etiqueta (p : viajero w) (n : ℕ) : uve (eleva w n)=uve w := by
  rw [uve,(salida p n).1,Nat.add_mul_mod_self_left];rfl

end CodexBResiduoDeLaUve
#print axioms CodexBResiduoDeLaUve.inyectiva
#print axioms CodexBResiduoDeLaUve.fecha
#print axioms CodexBResiduoDeLaUve.salida
#print axioms CodexBResiduoDeLaUve.etiqueta
