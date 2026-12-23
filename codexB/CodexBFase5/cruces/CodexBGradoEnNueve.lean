import CodexBGradoDeLaSalida

/- Codex B · El grado de entrada se lee en una trayectoria.
   Desde la segunda fecha interesan exactamente dos restos módulo 9. -/
namespace CodexBGradoEnNueve
open Salidas (T iterar)
open CodexBEncuentroDieciseis (viajero en)
open CodexBVisitaElegida (Cubierto Gana)
open CodexBUnaSalida (corte dentro)
open CodexBEntradaPorCapa (Lateral resto)
open CodexBGradoDeLaSalida (fechas grado cuenta limita seis otra)
open CodexBUmbralDeVentanas (despues)
variable {x w i j y z : ℕ}
set_option maxHeartbeats 950000
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes

def Admite (w i : ℕ) :=
  (i=0 ∧ w%3≠0) ∨ i=1 ∨ (2 ≤ i ∧ (iterar i w%9=2 ∨ iterar i w%9=8))

theorem cero (p : viajero w) : 0∈fechas w ↔ w%3≠0 := by
  constructor
  · rintro ⟨y,_,q,h,_⟩
    rw [iterar,T] at h
    have := resto p
    split at h
    · rcases q with q|q
      · have := CodexBNudoDeV.cuatro (en q)
        omega
      omega
    omega
  intro q
  exact ⟨2*w,by have := seis p;omega,.inr (by omega),
    by rw [iterar,T,ite_eq_left (by omega)];omega,by omega⟩

theorem uno (p : viajero w) : 1∈fechas w := by
  have a := CodexBNudoDeV.cuatro (en p)
  have h := seis p
  exact ⟨_,otra (by omega : 0+1<corte w) (by rw [iterar];omega)⟩

theorem otro (a : x%3≠0) (b : y%3≠0) (h : T x=T y) (d : x≠y) :
    T x%9=2 ∨ T x%9=8 := by
  unfold T at *
  split_ifs at * <;> omega

theorem abre (a : T x%9=2 ∨ T x%9=8) :
    ∃ y, y%3≠0 ∧ T y=T x ∧ y≠x := by
  by_cases p : x%2=1
  · exact ⟨3*x+1,by omega,by rw [T,T];split_ifs <;> omega,by omega⟩
  rw [T,ite_eq_left (by omega)] at a
  exact ⟨(x-1)/3,by omega,by rw [T,T];split_ifs <;> omega,by omega⟩

theorem interior (p : viajero w) (a : 0<j) (b : j+1<corte w) :
    j+1∈fechas w ↔ iterar (j+1) w%9=2 ∨ iterar (j+1) w%9=8 := by
  rw [CodexBVisita.paso]
  constructor
  · rintro ⟨y,_,q,e,d⟩
    have l : y%3≠0 := by
      rcases q with q|q
      · have := (dentro.mpr b).fecha y 1 q (by rw [iterar,iterar];exact e)
        omega
      exact q
    have u := d (by omega)
    rw [Nat.add_sub_cancel] at u
    rw [CodexBVisita.paso] at e
    exact otro (despues p a) l e.symm (Ne.symm u)
  intro r
  obtain ⟨y,l,e,g⟩ := abre r
  exact ⟨y,b,.inr l,by rwa [CodexBVisita.paso],by intro _;rwa [Nat.add_sub_cancel]⟩

theorem criterio (p : viajero w) :
    i∈fechas w ↔ i<corte w ∧ Admite w i := by
  have h := seis p
  by_cases l : i<corte w
  · rw [and_iff_right l,Admite]
    rcases i with _|(_|j)
    · simpa using cero p
    · simp [uno p]
    simpa using interior p (by omega : 0<j+1) l
  exact iff_of_false (fun g=>l (Finset.mem_range.mp (limita w g))) (fun g=>l g.1)

def prueba (w i : ℕ) := (i==0 && w%3!=0) || i==1 ||
    (decide (2 ≤ i) && (iterar i w%9==2 || iterar i w%9==8))

def total (w k : ℕ) := ((Finset.range k).filter (fun i=>prueba w i=true)).card

theorem exacta (p : viajero w) : grado w=total w (corte w) := by
  rw [cuenta,total,←Set.ncard_coe_finset]
  congr 1
  ext i
  simp [criterio p,prueba,Admite,or_assoc]

end CodexBGradoEnNueve
#print axioms CodexBGradoEnNueve.cero
#print axioms CodexBGradoEnNueve.uno
#print axioms CodexBGradoEnNueve.otro
#print axioms CodexBGradoEnNueve.abre
#print axioms CodexBGradoEnNueve.interior
#print axioms CodexBGradoEnNueve.criterio
#print axioms CodexBGradoEnNueve.exacta
