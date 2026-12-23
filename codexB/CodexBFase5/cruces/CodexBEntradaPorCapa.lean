import CodexBFugaEnLaRed

/- Codex B · Descripción local de todas las entradas al viajero w.
   En una fecha interior sólo puede entrar la otra preimagen de T. -/
namespace CodexBEntradaPorCapa
open Salidas (T iterar sumar)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBVisitaElegida
open CodexBEntradaDeTodos
open CodexBUnaSalida
open CodexBSeccionDeLaRed
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {w v u x y z i j : ℕ}
set_option maxHeartbeats 1300000

def Llega (w v : ℕ) := viajero v ∧ sigue v=w
def Lateral (w j y : ℕ) :=
  j<corte w ∧ Cubierto y ∧ T y = iterar j w ∧ (0<j → y≠iterar (j-1) w)

theorem resto (p : viajero w) : w%3≠2 := by
  have := (CodexBArranque.rasgo (CodexBPadresAltos.todas p)).2.1
  omega

theorem interior (g : Gana v i y) (h : i+1<corte v) : Gana v (i+1) (T y) := by
  have e := dentro.mpr h
  rwa [CodexBVisita.paso,g.llega] at e

theorem inversa (e : Llega w v) : Lateral w (cita v) (ultimo v) := by
  obtain ⟨p,rfl⟩ := e
  have h := (enlaza p).2.2.1
  refine ⟨h,punto p _,(siguiente p).trans (relevo p).llega.symm,?_⟩
  intro a g
  have t := final p
  rw [g] at t
  have b : cita v-1<corte (sigue v) := by omega
  obtain ⟨r,u⟩ := unico t (dentro.mpr b)
  have := inicia p
  rw [←r] at h
  omega

theorem directa (g : Lateral w j y) :
    Llega w (proyecta y) ∧ cita (proyecta y)=j ∧ ultimo (proyecta y)=y := by
  obtain ⟨a,q,f,b⟩ := g
  have t := elegido q
  have h : Gana w j (T y) := by rw [f];exact dentro.mpr a
  have m : edad y+1=corte (elige y) := by
    have s := anterior t
    by_contra! e
    obtain ⟨r,u⟩ := unico (interior t (by omega)) h
    have n : 0<j := by omega
    apply b n
    rw [←r,←u,Nat.add_sub_cancel,t.llega]
  have r : ultimo (elige y)=y := by
    rw [ultimo,←m,Nat.add_sub_cancel,t.llega]
  have d : punta (elige y)=T y := by rw [←siguiente t.origen,r]
  rw [(ganador t).1]
  exact ⟨⟨t.origen,by rw [sigue,d];exact (ganador h).1⟩,
    by rw [cita,d];exact (ganador h).2,r⟩

theorem unica (p : viajero w) (a : Lateral w j y) (b : Lateral w j z) : y=z := by
  obtain ⟨_,_,f,h⟩ := a
  obtain ⟨_,_,g,k⟩ := b
  cases j with
  | zero =>
    have := resto p
    rw [iterar,T] at f g
    split at f <;> split at g <;> omega
  | succ j =>
    have u := h (by omega)
    have v := k (by omega)
    rw [Nat.add_sub_cancel] at u v
    rw [CodexBVisita.paso,T,T] at f g
    split_ifs at f g <;> omega

theorem cita_unica (a : Llega w v) (b : Llega w u) (e : cita v=cita u) : v=u := by
  have p : viajero w := a.2 ▸ (enlaza a.1).1
  have h := inversa a
  rw [e] at h
  exact (biyeccion a.1 b.1).mp (unica p h (inversa b))

theorem cabe (w : ℕ) :
    (Set.BijOn cita {v | Llega w v} {j | ∃ y, Lateral w j y}) := by
  refine ⟨fun v a=>⟨_,inversa a⟩,fun _ a _ b e=>cita_unica a b e,?_⟩
  rintro j ⟨y,h⟩
  have t := directa h
  exact ⟨_,t.1,t.2.1⟩

end CodexBEntradaPorCapa
#print axioms CodexBEntradaPorCapa.resto
#print axioms CodexBEntradaPorCapa.inversa
#print axioms CodexBEntradaPorCapa.directa
#print axioms CodexBEntradaPorCapa.unica
#print axioms CodexBEntradaPorCapa.cita_unica
#print axioms CodexBEntradaPorCapa.cabe
