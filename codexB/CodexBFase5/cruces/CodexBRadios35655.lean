import CodexBFechaDelRelevo

/- Codex B · Las fronteras del representante que en el censo pequeño
   alcanza la primera bajada en 135. Cada plazo se prueba en ambos sentidos. -/
namespace CodexBRadios35655
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBAlcanceDeUnRelevo (fecha radio)
open CodexBFechaDelRelevo
set_option maxRecDepth 40000
set_option maxHeartbeats 200000000
set_option Elab.async false

theorem padre : viajero 35655 := by unfold viajero;decide +kernel
theorem otro : viajero 33951 := by unfold viajero;decide +kernel
theorem final : viajero 5247 := by unfold viajero;decide +kernel

theorem f0 : fecha 45 5633849=19 :=
  primera (w:=205851) (j:=18) (by unfold viajero;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem f1 : fecha 45 1204607=25 :=
  primera (w:=8450791) (j:=24) (by unfold viajero;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem f2 : fecha 45 1831567=8 :=
  primera (w:=643183) (j:=7) (by unfold viajero;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem f3 : fecha 45 1254608=29 :=
  primera (w:=579519) (j:=28) (by unfold viajero;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem f4 : fecha 45 13958=26 :=
  primera (w:=195823) (j:=25) (by unfold viajero;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem f5 : fecha 45 4724=32 :=
  primera (w:=471279) (j:=31) (by unfold viajero;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem f6 : fecha 45 198686=24 :=
  primera (w:=6272359) (j:=23) (by unfold viajero;decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem r0 : radio 45 35655 0=45 := rfl
theorem r1 : radio 45 35655 1=71 := proximo r0 (by decide +kernel) f0
theorem r2 : radio 45 35655 2=91 := proximo r1 (by decide +kernel) f1
theorem r3 : radio 45 35655 3=128 := proximo r2 (by decide +kernel) f2
theorem r4 : radio 45 35655 4=144 := proximo r3 (by decide +kernel) f3
theorem r5 : radio 45 35655 5=163 := proximo r4 (by decide +kernel) f4
theorem r6 : radio 45 35655 6=176 := proximo r5 (by decide +kernel) f5
theorem derecha : radio 45 33951 1=66 :=
  proximo (rfl : radio 45 33951 0=45) (by decide +kernel) f6

end CodexBRadios35655
#print axioms CodexBRadios35655.r4
#print axioms CodexBRadios35655.r5
#print axioms CodexBRadios35655.r6
#print axioms CodexBRadios35655.derecha
