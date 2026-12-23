import CodexBPorSeiscientosTreintaYNueve
import CodexBUnaFlechaImposible

/- Codex B · Todos los viajeros de la lista están aislados en
   las 39 tablas, son mínimos en la de 16 y el último se detiene. -/
namespace CodexBListaProtegida
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (Padre P traslada)
open CodexBReservaDeOnce (libre reserva facil)
open CodexBTresTritosDeReserva (guarda elige)
open CodexBAisladoDeLasUves (sin_salida)
open CodexBRutaAbierta (primera vacia)
open CodexBUnResiduoPorSalida (indice)
open CodexBResiduoTrazo (tamano)
open CodexBNudoDeV (En dentro)
open CodexBRedAmpliada (via)
open CodexBAjusteEnlace (Enlace compone rectangulo)
open CodexBPorSeiscientosTreintaYNueve (tramo)
open CodexBCadenasDeVeintisiete (PadreW ultimo exacta fin pasa)
open CodexBDeCualquierPadreACualquiera (Cruce)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {y x k h : ℕ} {r s : PadreW} {L : List PadreW}
set_option maxHeartbeats 1500000

def protegida : List PadreW → ℕ → ℕ → Prop
  | [],y,x => guarda y ∧ y=x ∧ fin x
  | r::L,y,x => guarda y ∧ ∃ z, En r.val z ∧ Cruce y z ∧ protegida L z x

def recorrido : List PadreW → ℕ → ℕ → Prop
  | [],y,x => y=x
  | r::L,y,x => ∃ z, En r.val z ∧ tramo y z ∧ recorrido L z x

def sirve : PadreW → List PadreW → Prop
  | _,[] => True
  | r,s::L => Enlace r.val s.val 27 17 tramo ∧ sirve s L

theorem lee (e : protegida L y x) : exacta L y x ∧ guarda y ∧ guarda x := by
  induction L generalizing y with
  | nil =>
    obtain ⟨a,rfl,b⟩ := e
    exact ⟨⟨rfl,b⟩,a,a⟩
  | cons s L ih =>
    obtain ⟨a,z,b,c,d⟩ := e
    obtain ⟨⟨f,g⟩,_,k⟩ := ih d
    exact ⟨⟨⟨z,b,c,f⟩,g⟩,a,k⟩

theorem fuerza (e : sirve r L) :
    Enlace r.val (ultimo r L).val (27*L.length) (17*L.length) (recorrido L) := by
  induction L generalizing r with
  | nil => exact ⟨0,by decide,0,by decide,fun _=>rfl⟩
  | cons s L ih =>
    rw [ultimo,List.length_cons,Nat.mul_succ,Nat.mul_succ,add_comm _ 27,add_comm _ 17]
    exact compone e.1 (ih e.2) fun _ _ _ b c=>⟨_,dentro s.property _,b,c⟩

def final (x : ℕ) := fin x ∧ iterar 16 x%4096=0

theorem remate (a : libre x) (b : final x) : guarda x := by
  refine ⟨?_,a.2⟩
  rintro y ⟨v,_,_,e,f⟩
  rcases primera e with ⟨rfl,_⟩|⟨_,_,_,_,g,_⟩
  · exact (vacia f a.1).1.symm
  exact (sin_salida b.2 g).elim

theorem termina (r : PadreW) : ∃ u<2^12, ∀ n, final (P r.val (u+2^12*n)) := by
  have c : iterar 16 r.val<3^(2+peso 16 r.val) := by
    rw [add_comm,pow_add]
    exact tamano (b:=3^2) (CodexBTachaPadres.padres.2 _ r.property).2
  obtain ⟨u,m,v,_,e⟩ := rectangulo (Nat.Coprime.pow (2+peso 16 r.val) 12
    (by decide : Nat.Coprime 3 2)) (by positivity) (by positivity) c (by decide : 0<2^12)
  refine ⟨u,m,fun n=>?_⟩
  let j := v+3^(2+peso 16 r.val)*n
  have f : iterar 16 (P r.val (u+2^12*n))=2^12*j := by
    rw [indice,mul_add (3^_),←add_assoc,e,zero_add]
    unfold j;ring
  refine ⟨?_,by rw [f];omega⟩
  rintro ⟨z,t⟩
  have a := t.impares
  rw [show 27=16+11 by rfl,Cota.sumaPeso,traslada _ le_rfl,f,
    show 2^12*j=2^11*(2*j) by ring,(CodexBPaso.quitar_pares _ _).2] at a
  have := CodexBTrazo.cota 16 r.val
  omega

theorem protege (a : libre y) (e : recorrido L y x) (b : final x) : protegida L y x := by
  induction L generalizing y with
  | nil =>
    rw [recorrido] at e
    subst y
    exact ⟨remate a b,rfl,b.1⟩
  | cons s L ih =>
    obtain ⟨z,c,⟨p,f⟩,d⟩ := e
    exact ⟨reserva p a,z,c,p,ih f d⟩

def completa (r : PadreW) (L : List PadreW) :=
    ∃ i<2^(27*L.length+12)*27, ∃ j<3^(17*L.length+3)*2^12, ∀ n,
      protegida L (P r.val (i+2^(27*L.length+12)*27*n))
        (P (ultimo r L).val (j+3^(17*L.length+3)*2^12*n))

theorem todas (e : sirve r L) : completa r L := by
  obtain ⟨b,c,d⟩ := elige r.property
  obtain ⟨u,m,a,v,g,p⟩ := CodexBHastaLaUltimaV.conserva (m:=3) (fuerza e) c
  obtain ⟨w,t,f⟩ := termina (ultimo r L)
  obtain ⟨q,l,z,_,h⟩ := rectangulo (Nat.Coprime.pow (17*L.length+3) 12
    (by decide : Nat.Coprime 3 2)) (by positivity) (by positivity) g t
  let A := 2^(27*L.length)*27
  let B := 3^(17*L.length+3)
  have eq : 2^(27*L.length+12)*27=A*2^12 := by unfold A;rw [pow_add];ring
  refine ⟨u+A*q,?_,v+B*q,?_,fun n=>?_⟩
  · have k := Nat.mul_le_mul_left A l
    change u<A at m
    rw [Nat.mul_succ] at k
    rw [eq];omega
  · have k := Nat.mul_le_mul_left B l
    change v<B at g
    rw [Nat.mul_succ] at k
    change _<B*2^12
    omega
  rw [eq,show u+A*q+A*2^12*n=u+A*(q+2^12*n) by ring,
    show v+B*q+3^(17*L.length+3)*2^12*n=v+B*(q+2^12*n) by unfold B;ring]
  apply protege _ (p (q+2^12*n)) _
  · apply facil (via (dentro r.property _))
    apply d
    change (u+A*(q+2^12*n))%27=b
    rw [show A=27*2^(27*L.length) by unfold A;ring,mul_assoc,Nat.add_mul_mod_self_left]
    exact a
  · rw [show v+B*(q+2^12*n)=w+2^12*(z+B*n) by
      rw [mul_add,←add_assoc,show v+B*q=w+2^12*z from h];ring]
    exact f _

end CodexBListaProtegida
#print axioms CodexBListaProtegida.lee
#print axioms CodexBListaProtegida.termina
#print axioms CodexBListaProtegida.todas
