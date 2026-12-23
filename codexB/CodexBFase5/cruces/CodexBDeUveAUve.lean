import CodexBResiduoDeLaUve

/- Codex B · De cada punto de unión al siguiente. Un intervalo
   de tiempo real ℓ consume exactamente ℓ bits, sin más tritos. -/
namespace CodexBDeUveAUve
open Salidas (iterar T sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (corte cita sigue punta plazo enlaza)
open CodexBTraduceGanador (mueve paso positivo)
open CodexBResiduoDeLaUve
open CodexBSeccionDeLaRed (largo tramo)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {w x y i j n : ℕ}
set_option maxHeartbeats 1650000

noncomputable def impares (w : ℕ) := peso (largo w) (punta w)

theorem sube (p : viajero x) (q : viajero y) (l : punta x≤punta y) :
    uve x=uve y ↔ ∃ n, y=eleva x n := by
  constructor
  · intro h
    obtain ⟨n,e⟩ := (Nat.modEq_iff_dvd' l (n:=M)).mp h
    refine ⟨n,inyectiva q (mantiene p n) ?_⟩
    rw [(salida p n).1,←e,Nat.add_sub_of_le l]
  rintro ⟨n,rfl⟩
  exact (etiqueta p n).symm

theorem misma (p : viajero x) (q : viajero y) (l : x≤y) :
    uve x=uve y ↔ ∃ n, y=eleva x n := by
  rcases le_total (punta x) (punta y) with a|a
  · exact sube p q a
  constructor
  · intro h
    obtain ⟨n,e⟩ := (sube q p a).mp h.symm
    have t : y≤x := by rw [e,eleva];omega
    exact ⟨0,by rw [eleva,mul_zero,add_zero,le_antisymm t l]⟩
  rintro ⟨n,rfl⟩
  exact (etiqueta p n).symm

theorem datos (p : viajero x) (q : viajero y) (e : uve x=uve y) :
    corte x=corte y ∧ cita x=cita y ∧ peso (corte x) x=peso (corte y) y ∧
    peso (cita x) (sigue x)=peso (cita y) (sigue y) ∧ escala x=escala y := by
  have a (w n : ℕ) (t : viajero w) : escala (eleva w n)=escala w := by
    unfold escala paso
    rw [(salida t n).2.1,fecha t n]
  rcases le_total x y with l|l
  · obtain ⟨n,rfl⟩ := (misma p q l).mp e
    obtain ⟨_,u,_,v,b⟩ := salida p n
    exact ⟨(fecha p n).symm,v.symm,u.symm,b.symm,(a _ n p).symm⟩
  obtain ⟨n,rfl⟩ := (misma q p l).mp e.symm
  obtain ⟨_,u,_,v,b⟩ := salida q n
  exact ⟨fecha q n,v,u,b,a _ n q⟩

theorem real (p : viajero w) :
    iterar (largo w) (punta w)=punta (sigue w) ∧
    peso (cita w) (sigue w)+impares w=peso (corte (sigue w)) (sigue w) := by
  obtain ⟨_,_,a,b⟩ := enlaza p
  have t : cita w+largo w=corte (sigue w) := Nat.add_sub_of_le a.le
  unfold impares punta
  rw [←b,←sumar,←Cota.sumaPeso,t]
  exact ⟨rfl,rfl⟩

theorem balance (p : viajero w) :
    paso 45 (cita w) (sigue w)*2^largo w=escala (sigue w)*3^impares w := by
  have a := (real p).2
  have b := (Cota.tope _ (sigue w)).trans (plazo (sigue w))
  have c := (enlaza p).2.2.1
  have e : 45-peso (cita w) (sigue w)=45-peso (corte (sigue w)) (sigue w)+impares w := by omega
  have f : 2^corte (sigue w)=2^cita w*2^largo w := by
    rw [←pow_add,largo,Nat.add_sub_of_le c.le]
  rw [escala,paso,paso,e,pow_add,f]
  ring

theorem copia (p : viajero w) (n : ℕ) :
    sigue (eleva w (2^largo w*n))=eleva (sigue w) (3^impares w*n) := by
  rw [(salida p _).2.2.1,mueve,←mul_assoc,balance p,mul_assoc];rfl

theorem obliga (p : viajero w) (e : uve (sigue w)=uve (sigue (eleva w n))) :
    2^largo w∣n := by
  have u := (salida p n).2.2.1
  have a : sigue w≤sigue (eleva w n) := by rw [u,mueve];omega
  obtain ⟨k,h⟩ := (misma (enlaza p).1 (enlaza (mantiene p n)).1 a).mp e
  rw [u,mueve,eleva,add_right_inj] at h
  have r : 3^impares w*n=2^largo w*k := by
    apply Nat.mul_left_cancel (show 0<escala (sigue w) from positivo _ _ _)
    rw [←mul_assoc,←balance p,mul_right_comm,h]
    ring
  exact ((show Nat.Coprime 2 3 by decide).pow _ _).dvd_of_dvd_mul_left ⟨k,r⟩

end CodexBDeUveAUve
#print axioms CodexBDeUveAUve.misma
#print axioms CodexBDeUveAUve.datos
#print axioms CodexBDeUveAUve.real
#print axioms CodexBDeUveAUve.balance
#print axioms CodexBDeUveAUve.copia
#print axioms CodexBDeUveAUve.obliga
