import CodexBVeintiochoNecesario

/- Codex B · Cualquier lista finita de padres aparece en orden
   como una cadena estrictamente descendente. El siguiente viajero
   queda determinado por el actual, aunque se permitan todos los
   sufijos de once pasos que cumplen la definición del cruce. -/
namespace CodexBCadenasDeVeintisiete
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBArranque (Padre P)
open CodexBNudoDeV (En dentro)
open CodexBAjusteEnlace (Enlace compone)
open CodexBDeCualquierPadreACualquiera (Cruce todos unico)
open CodexBRedDePlazo (grupo)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes

abbrev PadreW := {r // Padre r}

def ultimo (r : PadreW) : List PadreW → PadreW
  | [] => r
  | s::L => ultimo s L

def pasa : List PadreW → ℕ → ℕ → Prop
  | [],y,x => y=x
  | r::L,y,x => ∃ z, En r.val z ∧ Cruce y z ∧ pasa L z x

def fin (x : ℕ) := ¬∃ z, Cruce x z
def exacta (L : List PadreW) (y x : ℕ) := pasa L y x ∧ fin x
variable {r s : ℕ} {L K : List PadreW} {y x z : ℕ}

theorem realiza (r : PadreW) (L : List PadreW) :
    Enlace r.val (ultimo r L).val (27*L.length) (17*L.length) (pasa L) := by
  induction L generalizing r with
  | nil =>
    refine ⟨0,by decide,0,by decide,fun n=>?_⟩
    rfl
  | cons s L ih =>
    rw [ultimo,List.length_cons,Nat.mul_succ,Nat.mul_succ,add_comm _ 27,add_comm _ 17]
    exact compone (todos r.property s.property) (ih s) fun _ _ _ h b=>
      ⟨_,dentro s.property _,h,b⟩

theorem baja (h : pasa L y x) : x+L.length≤y := by
  induction L generalizing y with
  | nil => rw [pasa] at h;simp [h]
  | cons s L ih =>
    obtain ⟨z,_,c,f⟩ := h
    rw [List.length_cons]
    have := ih f
    have := c.orden
    omega

theorem identifica (a : En r y) (b : En s y) : r=s := a.2.symm.trans b.2

theorem determina (a : pasa L y x) (b : pasa K y z) (g : L.length=K.length) :
    L=K ∧ x=z := by
  induction L generalizing K y with
  | nil =>
    have q : K=[] := List.eq_nil_of_length_eq_zero g.symm
    subst K
    exact ⟨rfl,(show y=x from a).symm.trans b⟩
  | cons r L ih =>
    cases K with
    | nil => simp at g
    | cons s K =>
      obtain ⟨w,e,c,f⟩ := a
      obtain ⟨v,t,d,h⟩ := b
      obtain rfl := unico c d
      have m : r=s := Subtype.ext (identifica e t)
      obtain ⟨rfl,rfl⟩ := ih f h (by simpa using g)
      exact ⟨by rw [m],rfl⟩

theorem llega (h : pasa L y x) : iterar (27*L.length+1) y=T x := by
  induction L generalizing y with
  | nil => rw [pasa] at h;simp only [List.length_nil,mul_zero,zero_add,iterar,h]
  | cons r L ih =>
    obtain ⟨z,_,a,b⟩ := h
    rw [List.length_cons,Nat.mul_succ,show 27*L.length+27+1=28+27*L.length by omega,
      sumar,a.cita]
    have t := ih b
    rw [Nat.add_comm _ 1,sumar,iterar,iterar] at t
    exact t

theorem termina (y : ℕ) : ∃ L x, exacta L y x := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases e : ∃ z, Cruce y z
    · obtain ⟨z,g⟩ := e
      obtain ⟨L,x,h,b⟩ := ih z g.orden
      exact ⟨⟨_,g.menor⟩::L,x,⟨z,CodexBEncuentroDieciseis.en g.menor,g,h⟩,b⟩
    exact ⟨[],y,rfl,e⟩

theorem fija (a : exacta L y x) (b : exacta K y z) : L=K ∧ x=z := by
  induction L generalizing K y with
  | nil =>
    have u : y=x := a.1
    subst y
    cases K with
    | nil => exact ⟨rfl,b.1⟩
    | cons s K =>
      obtain ⟨v,_,c,_⟩ := b.1
      exact (a.2 ⟨v,c⟩).elim
  | cons r L ih =>
    obtain ⟨w,e,c,f⟩ := a.1
    cases K with
    | nil =>
      have u : y=z := b.1
      subst y
      exact (b.2 ⟨w,c⟩).elim
    | cons s K =>
      obtain ⟨v,t,d,h⟩ := b.1
      obtain rfl := unico c d
      have m : r=s := Subtype.ext (identifica e t)
      obtain ⟨rfl,rfl⟩ := ih ⟨f,a.2⟩ ⟨h,b.2⟩
      exact ⟨by rw [m],rfl⟩

end CodexBCadenasDeVeintisiete
#print axioms CodexBCadenasDeVeintisiete.realiza
#print axioms CodexBCadenasDeVeintisiete.baja
#print axioms CodexBCadenasDeVeintisiete.determina
#print axioms CodexBCadenasDeVeintisiete.llega
#print axioms CodexBCadenasDeVeintisiete.termina
#print axioms CodexBCadenasDeVeintisiete.fija
