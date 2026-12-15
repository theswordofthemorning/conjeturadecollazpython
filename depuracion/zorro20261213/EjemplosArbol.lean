/- Dos progresiones con C₂ y sin F al principio. Las dos salidas
   posibles de la decisión se certifican en el núcleo. -/
import FechaUniversal
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000

theorem soloIdentidad {n H : Nat} (p : 0<n)
    (e : limpia H n (H+5) 0 (peso H n+2) (iterar H n)=true) :
    ¬PotencialF n H := by
  intro g
  have a := (enTestigo p).mp g
  rw [directaListo (by omega),(alzarNueve H n _).1,(alzarNueve H n _).2] at a
  obtain ⟨m,j,_,l,v⟩ := a
  have := (leer e v).2.1
  omega

theorem ternaQuince : HayDos 26367 15 := by
  refine ⟨15839,?_,⟨15838,0,?_,?_,?_⟩,⟨6591,13,?_,?_,?_⟩⟩
  all_goals try unfold Alcanza
  all_goals decide +kernel

theorem ternaVeintitres : HayDos 10917631 23 := by
  refine ⟨6224954,?_,⟨6224953,0,?_,?_,?_⟩,⟨3886207,12,?_,?_,?_⟩⟩
  all_goals try unfold Alcanza
  all_goals decide +kernel

theorem sinArbol : ¬Uniforme 26367 15 := by
  rw [decideArbol (K:=13) (r:=2963) (by decide) ternaQuince
    (by decide +kernel) (by decide +kernel)]
  exact soloIdentidad (by decide) (by decide +kernel)

theorem sinDirectaBase (t : Nat) : ¬Directa (10917631+9*2^23*t) 23 := by
  have e : ¬PotencialF 10917631 23 := soloIdentidad (by decide) (by decide +kernel)
  intro d
  rw [directaListo (by omega),(alzarNueve 23 _ t).1,(alzarNueve 23 _ t).2] at d
  exact e (potencialDeListo (by decide +kernel) d)

theorem unPaso (t : Nat) : Directa (10917631+9*2^23*t) 24 := by
  have a : Directa 10917631 24 := by
    apply daDirecta
    refine ⟨8188223,22,by decide,by decide,?_⟩
    unfold Alcanza
    decide +kernel
  have b : Directa 86415103 24 := by
    apply daDirecta
    refine ⟨73907512,0,by decide,by decide,?_⟩
    unfold Alcanza
    decide +kernel
  rcases Nat.mod_two_eq_zero_or_one t with h|h
  · rw [show 10917631+9*2^23*t=10917631+9*2^24*(t/2) by omega]
    exact subeF (by decide) a _
  · rw [show 10917631+9*2^23*t=86415103+9*2^24*(t/2) by omega]
    exact subeF (by decide) b _

#print axioms ternaQuince
#print axioms ternaVeintitres
#print axioms sinArbol
#print axioms sinDirectaBase
#print axioms unPaso
end RamaImpar
