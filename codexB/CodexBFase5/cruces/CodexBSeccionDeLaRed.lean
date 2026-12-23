import CodexBSumidero159
import CodexBTablaDeUnaSalida

/- Codex B · El último punto de cada tramo define una sección de
   la órbita original. El sucesor corresponde al primer retorno. -/
namespace CodexBSeccionDeLaRed
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBVisitaElegida
open CodexBEntradaDeTodos
open CodexBUnaSalida
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y z i j n : ℕ}
set_option maxHeartbeats 1200000

noncomputable def ultimo (w : ℕ) := iterar (corte w-1) w
noncomputable def largo (w : ℕ) := corte (sigue w)-cita w
def Marca (x : ℕ) := ∃ w, viajero w ∧ ultimo w=x

theorem final (p : viajero w) : Gana w (corte w-1) (ultimo w) :=
  dentro.mpr (by have := inicia p;omega)

theorem recupera (p : viajero w) : proyecta (ultimo w)=w := (ganador (final p)).1

theorem biyeccion (p : viajero w) (q : viajero x) : ultimo w=ultimo x ↔ w=x :=
  ⟨fun e=>by rw [←recupera p,e,recupera q],congrArg _⟩

theorem marca (g : Gana w i z) : Marca z ↔ i+1=corte w := by
  constructor
  · rintro ⟨v,q,h⟩
    have a := final q
    rw [h] at a
    obtain ⟨rfl,e⟩ := unico g a
    have := anterior g
    omega
  intro e
  exact ⟨w,g.origen,by rw [ultimo,←e,Nat.add_sub_cancel];exact g.llega⟩

theorem siguiente (p : viajero w) : T (ultimo w)=punta w := by
  rw [ultimo,←CodexBVisita.paso,Nat.sub_add_cancel (inicia p)]
  rfl

theorem tramo (p : viajero w) : 0<largo w ∧ largo w≤45 := by
  have a := (enlaza p).2.2.1
  have b := plazo (sigue w)
  unfold largo
  omega

theorem visita (p : viajero w) (a : 0<j) (b : j≤largo w) :
    Gana (sigue w) (cita w+(j-1)) (iterar j (ultimo w)) := by
  have h := (relevo p).llega
  have f : iterar j (ultimo w) = iterar (cita w+(j-1)) (sigue w) := by
    rw [sumar,h,←siguiente p]
    cases j with
    | zero => omega
    | succ j => rw [iterar,Nat.add_sub_cancel]
  rw [f]
  unfold largo at b
  exact dentro.mpr (by omega)

theorem retorno (p : viajero w) :
    iterar (largo w) (ultimo w)=ultimo (sigue w) := by
  have h := (visita p (tramo p).1 le_rfl).llega
  have a := (enlaza p).2.2.1
  rw [←h,ultimo,show cita w+(largo w-1)=corte (sigue w)-1 by unfold largo;omega]

theorem primero (p : viajero w) (a : 0<j) (b : j≤largo w) :
    Marca (iterar j (ultimo w)) ↔ j=largo w := by
  rw [marca (visita p a b)]
  unfold largo at *
  omega

theorem proxima (g : Gana w i z) :
    iterar (corte w-1-i) z=ultimo w ∧ corte w-1-i<45 := by
  have l := anterior g
  have t := plazo w
  rw [←g.llega,←sumar,Nat.add_sub_of_le (show i≤corte w-1 by omega)]
  exact ⟨rfl,by omega⟩

theorem cubre_todos (p : 0<x) : ∃ j, Marca (iterar j x) := by
  have h := elegido (esta p)
  exact ⟨espera x+(corte (proyecta x)-1-edad (entrada x)),by rw [sumar];exact ⟨_,h.origen,(proxima h).1.symm⟩⟩

theorem uno : ultimo 159=1 ∧ largo 159=2 := by
  have f := CodexBSumidero159.fechas
  rw [ultimo,largo,f.2.2,f.1,f.2.1]
  exact ⟨CodexBSumidero159.datos.2.2.2.1,rfl⟩

end CodexBSeccionDeLaRed
#print axioms CodexBSeccionDeLaRed.recupera
#print axioms CodexBSeccionDeLaRed.biyeccion
#print axioms CodexBSeccionDeLaRed.marca
#print axioms CodexBSeccionDeLaRed.tramo
#print axioms CodexBSeccionDeLaRed.visita
#print axioms CodexBSeccionDeLaRed.retorno
#print axioms CodexBSeccionDeLaRed.primero
#print axioms CodexBSeccionDeLaRed.cubre_todos
#print axioms CodexBSeccionDeLaRed.uno
