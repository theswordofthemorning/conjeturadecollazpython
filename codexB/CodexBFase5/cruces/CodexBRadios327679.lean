import CodexBFechaDelRelevo

/- Codex B · Los cuatro primeros avances exactos desde P_327679(0).
   La minimalidad de cada fecha se comprueba de forma independiente. -/
namespace CodexBRadios327679
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBAlcanceDeUnRelevo (fecha radio)
open CodexBFechaDelRelevo
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false

theorem padre : viajero 327679 := by unfold viajero;decide +kernel
theorem uno : fecha 45 17257616=33 :=
  primera (w:=3443741799) (j:=32) (by unfold viajero;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
theorem dos : fecha 45 1023830=18 :=
  primera (w:=505023) (j:=17) (by unfold viajero;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
theorem tres : fecha 45 12163=27 :=
  primera (w:=113767) (j:=26) (by unfold viajero;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
theorem cuatro : fecha 45 917=21 :=
  primera (w:=3615) (j:=20) (by unfold viajero;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
theorem otro : fecha 45 4616=11 :=
  primera (w:=159) (j:=10) (by unfold viajero;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem r0 : radio 45 327679 0=45 := rfl
theorem r1 : radio 45 327679 1=57 := proximo r0 (by decide +kernel) uno
theorem r2 : radio 45 327679 2=84 := proximo r1 (by decide +kernel) dos
theorem r3 : radio 45 327679 3=102 := proximo r2 (by decide +kernel) tres
theorem r4 : radio 45 327679 4=126 := proximo r3 (by decide +kernel) cuatro
theorem r27 : radio 45 27 1=79 :=
  proximo (rfl : radio 45 27 0=45) (by decide +kernel) otro

theorem corta : distintas 102 225 327679 27=true := by decide +kernel
theorem larga : distintas 126 45 327679 27=true := by decide +kernel
theorem llega : iterar 122 327679=iterar 64 27 := by decide +kernel

end CodexBRadios327679
#print axioms CodexBRadios327679.r4
#print axioms CodexBRadios327679.r27
#print axioms CodexBRadios327679.corta
#print axioms CodexBRadios327679.larga
#print axioms CodexBRadios327679.llega
