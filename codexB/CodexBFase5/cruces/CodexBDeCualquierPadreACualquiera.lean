import CodexBDieciochoImpares
import CodexBParejasDeSubfamilias

/- Codex B · Para cada uno de los 6800 por 6800 pares ordenados
   se construye una pareja de subfamilias enteras. En este caso
   se elige primero el padre del mayor que se va a tachar. -/
namespace CodexBDeCualquierPadreACualquiera
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBArranque (Padre P)
open CodexBAjusteEnlace (Enlace)
open CodexBNudoDeV (En cuatro)
open CodexBUltimoBrazo (V)
open CodexBRedDePlazo (toca)
open CodexBRedAmpliada (via)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBCincoDescartes (Descarta descarta)
open CodexBOncePasosDeV (sufijo sirve elige)
open CodexBCruceVeintisiete (por puente peso_total construye)
open CodexBDieciochoImpares (orden no_baja)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s q y x v w : ℕ}

structure Cruce (y x : ℕ) : Prop where
  mayor : viajero y
  menor : viajero x
  orden : x<y
  vertice : iterar 27 y=V x
  cita : iterar 28 y=T x
  impares : peso 27 y=18
  sigue_alto : ∀ i, 0 < i → i≤28 → y < iterar i y
  pierde : Descarta y x

theorem pasa (h : por r s q y x) (g : sirve (peso 16 r) q (V s%27)) : Cruce y x := by
  have a := via h.1
  have b := via h.2.1
  obtain ⟨j,c⟩ := h.2.2.1
  have d := h.2.2.2
  have m := peso_total h.1 g c
  have l := orden a m d
  have t : iterar 28 y=T x := by
    have f := cuatro h.2.1
    rw [show 28=27+1 by rfl,sumar,d,iterar,iterar,T,T,V]
    split_ifs <;> omega
  refine ⟨a,b,l,d,t,m,(fun _=>no_baja h g),descarta ((by decide : 0<27).trans_le (grande b)) l ?_⟩
  exact (CodexBIdentidad.shortcut _ _).mpr ⟨28,1,by rw [t,iterar,iterar]⟩

theorem todos (p : Padre r) (f : Padre s) : Enlace r s 27 17 Cruce := by
  obtain ⟨u,h,v,g,a⟩ := CodexBCruceVeintisiete.todos p f
  exact ⟨u,h,v,g,fun n=>pasa (a n) (elige p f)⟩

theorem enlace (p : Cruce y x) : toca 28 y x :=
  ⟨p.mayor,p.menor,28,le_rfl,1,by decide,by rw [p.cita,iterar,iterar]⟩

theorem unico (h : Cruce y x) (g : Cruce y v) : x=v := by
  have e := h.vertice.symm.trans g.vertice
  unfold V at e
  omega

theorem tritos (p : Padre r) (f : Padre s) (b k : ℕ) (l : b<3^k) :
    ∃ u<2^27*3^k, u%3^k=b ∧ ∃ v<3^(17+k), ∀ n,
      Cruce (P r (u+2^27*3^k*n)) (P s (v+3^(17+k)*n)) := by
  obtain ⟨u,h,v,j,t⟩ := todos p f
  obtain ⟨i,g,a,q,e⟩ := CodexBAjusteEnlace.rectangulo
    (Nat.Coprime.pow 27 k (by decide : Nat.Coprime 2 3)) (by positivity) (by positivity) h l
  refine ⟨u+2^27*i,?_,by rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l],v+3^17*i,?_,?_⟩
  · have w := Nat.mul_le_mul_left (2^27) g
    rw [Nat.mul_succ] at w;omega
  · have w := Nat.mul_le_mul_left (3^17) g
    rw [Nat.mul_succ] at w;rw [pow_add];omega
  intro n
  simpa only [mul_add,←mul_assoc,←add_assoc,pow_add] using t (i+3^k*n)

end CodexBDeCualquierPadreACualquiera
#print axioms CodexBDeCualquierPadreACualquiera.pasa
#print axioms CodexBDeCualquierPadreACualquiera.todos
#print axioms CodexBDeCualquierPadreACualquiera.unico
#print axioms CodexBDeCualquierPadreACualquiera.tritos
