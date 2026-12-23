import CodexBLimiteDelBucle

/- Codex B · No hay excepciones pequeñas. Si un punto de unión está
   en el mapa, aparece toda su clase de residuos hasta abajo. -/
namespace CodexBBajarUnaUve
open Salidas (T iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBVisitaElegida (Gana unico cubre punto)
open CodexBUnaSalida (corte punta inicia plazo dentro)
open CodexBResiduoDeLaUve
open CodexBTraduceGanador
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves (Trazo)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {w v y z d i n D : ℕ}
set_option maxHeartbeats 1450000

theorem fiel (p : viajero v) (l : i≤D) (n : ℕ) :
    i<corte (mueve D i v n) ↔ i<corte v := by
  constructor
  · intro h
    obtain ⟨x,j,g⟩ := cubre (punto p i)
    have t := g.fecha _ i p rfl
    have a := ganador g (t.trans l) n
    have b := dentro.mpr h
    rw [(avanza ((Cota.tope i v).trans l) n).1] at b
    obtain ⟨f,rfl⟩ := unico b a
    rw [CodexBResiduoDeLaUve.una l f]
    exact CodexBUnaSalida.anterior g
  intro h
  exact CodexBUnaSalida.anterior (ganador (dentro.mpr h) l n)

theorem recupera (p : viajero v) (a : i≤45) (b : corte (mueve 45 i v n) = i) : corte v = i := by
  have u : ¬i<corte v := (fiel p a n).not.mp (by rw [b];omega)
  cases i with
  | zero => omega
  | succ i =>
    let D := 45-peso 1 (iterar i v)
    have l : i≤D := by unfold D;have := Cota.tope 1 (iterar i v);omega
    have e : mueve 45 (i+1) v n=mueve D i v (2*n) := by
      rw [mueve,mueve,paso,paso,Cota.sumaPeso,pow_succ,show 45-(peso i v+peso 1 (iterar i v))=D-peso i v
        by unfold D;omega]
      ring
    rw [e] at b
    have t := (fiel p l (2*n)).mp (by rw [b];omega)
    omega

theorem abajo (p : viajero w) (e : punta w=z+M*n) :
    ∃ v, viajero v ∧ punta v=z ∧ w=eleva v n := by
  rw [M,mul_assoc] at e
  obtain ⟨v,q,f,t,_⟩ := anterior (plazo w) p e
  have k := recupera q (plazo w) (by rw [←t])
  exact ⟨v,q,by rw [punta,k,f],by rw [eleva,escala,k];exact t⟩

theorem todas (p : viajero w) (e : punta w ≡ z [MOD M]) :
    ∃! v, viajero v ∧ punta v=z := by
  suffices ∃ v, viajero v ∧ punta v=z by
    obtain ⟨v,q,f⟩ := this
    exact ⟨v,⟨q,f⟩,fun x h=>inyectiva h.1 q (h.2.trans f.symm)⟩
  rcases le_total z (punta w) with l|l
  · obtain ⟨n,f⟩ := (Nat.modEq_iff_dvd' l).mp e.symm
    obtain ⟨v,q,g,_⟩ := abajo p (n:=n) (z:=z) (by rw [←f,Nat.add_sub_of_le l])
    exact ⟨v,q,g⟩
  obtain ⟨n,f⟩ := (Nat.modEq_iff_dvd' l).mp e
  exact ⟨_,mantiene p n,by rw [(salida p n).1,←f,Nat.add_sub_of_le l]⟩

theorem todos (p : viajero w) (e : punta w ≡ z [MOD M*2^reloj w d]) :
    ∃! v, viajero v ∧ Trazo w v d ∧ punta v=z := by
  obtain ⟨v,⟨q,f⟩,h⟩ := todas p (Nat.ModEq.of_mul_right _ e)
  exact ⟨v,⟨q,(CodexBCongruenciaDeTramos.puntas p q).mpr (by rw [f];exact e),f⟩,
    fun x a=>h x ⟨a.1,a.2.2⟩⟩

theorem positiva (p : viajero w) : 0<punta w :=
  BasesPadres.positivo _ _ (by have := grande p;omega)

end CodexBBajarUnaUve
#print axioms CodexBBajarUnaUve.fiel
#print axioms CodexBBajarUnaUve.recupera
#print axioms CodexBBajarUnaUve.abajo
#print axioms CodexBBajarUnaUve.todas
#print axioms CodexBBajarUnaUve.todos
