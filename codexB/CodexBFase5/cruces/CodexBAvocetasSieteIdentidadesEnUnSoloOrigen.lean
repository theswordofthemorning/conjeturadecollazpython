import CodexBAvocetasLaMismaIdentidadResisteUnRetrasoPrescrito

/- Codex B · R2121 · Avocetas. Siete identidades en el mismo padre,
con cada vez más plazo propio y menor precisión ternaria. Los cortes
que prueban su necesidad se comprueban aparte. -/
namespace CodexBAvocetasSieteIdentidadesEnUnSoloOrigen
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (Unica)
open CodexBAvocetasLaCitaYLosPesosDanLaReglaEnLaEsquina (regla)

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

def origen : ℕ := 442435204746949596415737535587385743291115690246141587121418506856435518449844551

theorem padre : origen%589824=196935 ∧
    origen%2^24=11796676935%2^24 := by decide +kernel

theorem siete :
    Unica origen 16 154 ∧
    Unica origen 17 108 ∧
    Unica origen 19 76 ∧
    Unica origen 20 52 ∧
    Unica origen 21 23 ∧
    Unica origen 23 9 ∧
    Unica origen 24 2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply regla (d:=16) (k:=260) (p:=166) (w:=12)
      (y:=417345170126834540557535711872894128878289214409867792384105108051435141367595007) <;> decide +kernel
  · apply regla (d:=17) (k:=188) (p:=121) (w:=13)
      (y:=391636738782105609611064037681500852581687451452972521828338525008049532758392831) <;> decide +kernel
  · apply regla (d:=19) (k:=139) (p:=89) (w:=13)
      (y:=322280328494944460863463271219103576335263620938971323277725710500988205081296895) <;> decide +kernel
  · apply regla (d:=20) (k:=102) (p:=66) (w:=14)
      (y:=331134229031782817159205939674500444586366593709446012589175654461179849217146879) <;> decide +kernel
  · apply regla (d:=21) (k:=57) (p:=38) (w:=15)
      (y:=322953995590763307398594610248249575830651197470790380601011700839374686372233215) <;> decide +kernel
  · apply regla (d:=23) (k:=37) (p:=24) (w:=15)
      (y:=368280160268964191824185529800524717679298860386769484499178012311936164928225023) <;> decide +kernel
  · apply regla (d:=24) (k:=0) (p:=0) (w:=15)
      (y:=378397798922058242121753170165573859429961023663442894365646354136577582701063374) <;> decide +kernel

end CodexBAvocetasSieteIdentidadesEnUnSoloOrigen
#print axioms CodexBAvocetasSieteIdentidadesEnUnSoloOrigen.padre
#print axioms CodexBAvocetasSieteIdentidadesEnUnSoloOrigen.siete
