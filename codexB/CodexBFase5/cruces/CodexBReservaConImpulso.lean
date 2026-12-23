import CodexBImpulsoDelUltimo
import CodexBTablaDeLosObstaculos

/- Codex B · El impulso del último no abre ninguna salida de las
   39 tablas. Se conserva el aislamiento hasta el final de la lista. -/
namespace CodexBReservaConImpulso
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBArranque (Padre P)
open CodexBNudoDeV (En dentro cuatro)
open CodexBCincoPuertas (cinco puerta)
open CodexBUltimoBrazo (V)
open CodexBTextoDeUves (enlace Pieza)
open CodexBRutaAbierta (primera vacia)
open CodexBTresTritosDeReserva (guarda elige)
open CodexBReservaDeOnce (libre reserva facil)
open CodexBCadenasDeVeintisiete (fin PadreW ultimo)
open CodexBListaProtegida (recorrido protegida sirve fuerza)
open CodexBTablaDeLosObstaculos (columnas todos)
open CodexBImpulsoDelUltimo (lanza paridad ajuste para)
open CodexBAjusteEnlace (rectangulo)
open CodexBRedAmpliada (via)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y n i k : ℕ} {r : PadreW} {L : List PadreW}
set_option maxHeartbeats 1800000

theorem no_once {a : ℕ} (e : En a y) : y%32≠11 := by
  have u := List.all_eq_true.mp todos _ e.1
  rw [decide_eq_true_eq,←e.2,Nat.mod_mod_of_dvd _ (by decide : 128∣589824)] at u
  simp only [columnas,List.mem_cons,List.not_mem_nil,or_false] at u
  omega

theorem cerrado (h : lanza n x) {d : Pieza} (e : enlace d x y) : False := by
  have l := paridad h
  cases d with
  | una r s =>
    rw [enlace] at e
    have v := cuatro e.2.1
    have t := no_once e.2.1
    rw [show 16=14+2 by decide,sumar,e.2.2,V] at l
    simp only [iterar,T] at l
    split_ifs at l <;> omega
  | dos r s =>
    rw [enlace] at e
    obtain ⟨j,f⟩ := e.2.2.1
    rw [f,puerta] at l
    split_ifs at l <;> omega

theorem remate (a : libre x) (b : lanza n x) : guarda x := by
  refine ⟨?_,a.2⟩
  rintro y ⟨v,_,_,e,f⟩
  rcases primera e with ⟨rfl,_⟩|⟨_,_,_,_,g,_⟩
  · exact (vacia f a.1).1.symm
  exact (cerrado b g).elim

theorem protege (a : libre y) (e : recorrido L y x) (b : lanza n x) (f : fin x) :
    protegida L y x := by
  induction L generalizing y with
  | nil =>
    rw [recorrido] at e
    subst y
    exact ⟨remate a b,rfl,f⟩
  | cons s L ih =>
    obtain ⟨z,c,⟨p,g⟩,d⟩ := e
    exact ⟨reserva p a,z,c,p,ih g d⟩

def completa (r : PadreW) (L : List PadreW) (k : ℕ) :=
    ∃ i<2^(27*L.length+(k+3))*27, ∃ j<3^(17*L.length+3)*2^(k+3), ∀ n,
      let y := P r.val (i+2^(27*L.length+(k+3))*27*n)
      let x := P (ultimo r L).val (j+3^(17*L.length+3)*2^(k+3)*n)
      protegida L y x ∧ lanza k x

theorem todas (e : sirve r L) (largo : 8≤k) : completa r L k := by
  obtain ⟨b,c,d⟩ := elige r.property
  obtain ⟨u,m,a,v,g,p⟩ := CodexBHastaLaUltimaV.conserva (m:=3) (fuerza e) c
  obtain ⟨w,t,f⟩ := ajuste (ultimo r L) k
  obtain ⟨q,l,z,_,h⟩ := rectangulo (Nat.Coprime.pow (17*L.length+3) (k+3)
    (by decide : Nat.Coprime 3 2)) (by positivity) (by positivity) g t
  let A := 2^(27*L.length)*27
  let B := 3^(17*L.length+3)
  have eq : 2^(27*L.length+(k+3))*27=A*2^(k+3) := by unfold A;rw [pow_add];ring
  refine ⟨u+A*q,?_,v+B*q,?_,fun n=>?_⟩
  · have h1 := Nat.mul_le_mul_left A l
    change u<A at m
    rw [Nat.mul_succ] at h1
    rw [eq];omega
  · have h1 := Nat.mul_le_mul_left B l
    change v<B at g
    rw [Nat.mul_succ] at h1
    change _<B*2^(k+3)
    omega
  dsimp only
  rw [eq,show u+A*q+A*2^(k+3)*n=u+A*(q+2^(k+3)*n) by ring,
    show v+B*q+3^(17*L.length+3)*2^(k+3)*n=v+B*(q+2^(k+3)*n) by unfold B;ring]
  have fin1 : lanza k (P (ultimo r L).val (v+B*(q+2^(k+3)*n))) := by
    rw [show v+B*(q+2^(k+3)*n)=w+2^(k+3)*(z+B*n) by
      rw [mul_add,←add_assoc,show v+B*q=w+2^(k+3)*z from h];ring]
    exact f _
  refine ⟨protege ?_ (p (q+2^(k+3)*n)) fin1
     (para (r:=ultimo r L) (dentro (ultimo r L).property _) fin1 largo),fin1⟩
  apply facil (via (dentro r.property _))
  apply d
  rw [show A=27*2^(27*L.length) by unfold A;ring,mul_assoc,Nat.add_mul_mod_self_left]
  exact a

end CodexBReservaConImpulso
#print axioms CodexBReservaConImpulso.cerrado
#print axioms CodexBReservaConImpulso.protege
#print axioms CodexBReservaConImpulso.todas
