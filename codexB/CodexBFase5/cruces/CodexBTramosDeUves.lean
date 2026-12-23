import CodexBDeUveAUve

/- Codex B · El código de n aristas incluye las dos puntas.
   Los relojes del mapa y de la órbita se componen sin holgura. -/
namespace CodexBTramosDeUves
open Salidas (iterar T sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (corte cita sigue punta enlaza)
open CodexBResiduoDeLaUve
open CodexBSeccionDeLaRed (largo)
open CodexBRelojDeMarcas (reloj)
open CodexBDeUveAUve
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {w x y i j n : ℕ}
set_option maxHeartbeats 1650000

def Trazo (x y n : ℕ) := ∀ i≤n, uve (sigue^[i] x)=uve (sigue^[i] y)
noncomputable def total (w n : ℕ) := peso (reloj w n) (punta w)

theorem inicio (h : Trazo x y n) : uve x=uve y := h 0 (Nat.zero_le _)

theorem extiende : Trazo x y (n+1) ↔ uve x=uve y ∧ Trazo (sigue x) (sigue y) n := by
  constructor
  · intro h
    exact ⟨inicio h,fun i l=>by
      have u := h (i+1) (by omega)
      rwa [Function.iterate_succ_apply,Function.iterate_succ_apply] at u⟩
  rintro ⟨g,h⟩ (_|i) s
  · exact g
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
  exact h i (by omega)

theorem parte (p : viajero w) (n : ℕ) :
    total w (n+1) = impares w+total (sigue w) n := by
  rw [total,reloj,Cota.sumaPeso,(real p).1];rfl

theorem union (p : viajero w) (n : ℕ) :
    iterar (reloj w n) (punta w)=punta (sigue^[n] w) := by
  induction n generalizing w with
  | zero => rw [reloj,iterar];rfl
  | succ n ih =>
    rw [reloj,sumar,(real p).1,Function.iterate_succ_apply,ih (enlaza p).1]

theorem relojes (p : viajero x) (q : viajero y) (h : Trazo x y n) :
    reloj x n=reloj y n ∧ total x n=total y n := by
  induction n generalizing x y with
  | zero => simp only [total,reloj,peso,and_self]
  | succ n ih =>
    obtain ⟨e,f⟩ := extiende.mp h
    obtain ⟨r,s⟩ := ih (enlaza p).1 (enlaza q).1 f
    obtain ⟨_,b,_,d,_⟩ := datos p q e
    obtain ⟨a,_,c,_⟩ := datos (enlaza p).1 (enlaza q).1 (inicio f)
    have t := (real p).2
    have u := (real q).2
    rw [d,c] at t
    rw [parte p,parte q,reloj,reloj,largo,largo,a,b,r,s,show impares x = impares y by omega]
    exact ⟨rfl,rfl⟩

theorem realiza (p : viajero w) (n b : ℕ) :
    Trazo w (eleva w (2^reloj w n*b)) n ∧
    sigue^[n] (eleva w (2^reloj w n*b))=eleva (sigue^[n] w) (3^total w n*b) := by
  induction n generalizing w b with
  | zero =>
    rw [total,reloj,peso,pow_zero,pow_zero,one_mul]
    exact ⟨fun i l=>by rw [show i=0 by omega];exact (etiqueta p b).symm,rfl⟩
  | succ n ih =>
    rw [extiende,Function.iterate_succ_apply,Function.iterate_succ_apply,parte p,
      reloj,pow_add,mul_assoc,copia p,pow_add,mul_assoc]
    have t := ih (enlaza p).1 (3^impares w*b)
    rw [mul_left_comm (3^impares w) (2^reloj (sigue w) n),
      mul_left_comm (3^impares w) (3^total (sigue w) n)]
    exact ⟨⟨(etiqueta p _).symm,t.1⟩,t.2⟩

theorem fuerza (p : viajero w) (h : Trazo w (eleva w i) n) : 2^reloj w n∣i := by
  induction n generalizing w i with
  | zero => rw [reloj,pow_zero];exact one_dvd _
  | succ n ih =>
    have g := (extiende.mp h).2
    obtain ⟨b,rfl⟩ := obliga p (inicio g)
    rw [copia p] at g
    have a := ih (enlaza p).1 g
    rw [reloj,pow_add]
    exact Nat.mul_dvd_mul_left _ (((show Nat.Coprime 2 3 by decide).pow _ _).dvd_of_dvd_mul_left a)

theorem exacto (p : viajero x) (q : viajero y) (l : x≤y) :
    Trazo x y n ↔ ∃ b, y=eleva x (2^reloj x n*b) := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := (misma p q l).mp (inicio h)
    obtain ⟨b,rfl⟩ := fuerza p h
    exact ⟨b,rfl⟩
  rintro ⟨b,rfl⟩
  exact (realiza p _ _).1

end CodexBTramosDeUves
#print axioms CodexBTramosDeUves.union
#print axioms CodexBTramosDeUves.relojes
#print axioms CodexBTramosDeUves.realiza
#print axioms CodexBTramosDeUves.fuerza
#print axioms CodexBTramosDeUves.exacto
