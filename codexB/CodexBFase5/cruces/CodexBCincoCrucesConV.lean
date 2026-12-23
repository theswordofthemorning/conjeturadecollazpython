import CodexBSubfamiliaConV

/- Codex B · En cada uno de los cinco padres hay una subfamilia
   completa de mínimos de la primera red, descartados por V. -/
namespace CodexBCincoCrucesConV
open CodexBSubfamiliaConV
open CodexBCruzarConV (Cruce)
open CodexBArranque (P)
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000
set_option Elab.async false

def f0 : Datos := ⟨65535,117238,54,12,279579,108535,46,68⟩
def f1 : Datos := ⟨262143,200606,48,11,26863,146738,41,60⟩
def f2 : Datos := ⟨327679,1437,51,5,574183,1182,37,53⟩
def f3 : Datos := ⟨458751,103053,59,16,98631,80497,53,83⟩
def f4 : Datos := ⟨524287,66507,35,11,151023,60742,33,52⟩

theorem caso0 : f0.correcto := by decide +kernel
theorem caso1 : f1.correcto := by decide +kernel
theorem caso2 : f2.correcto := by decide +kernel
theorem caso3 : f3.correcto := by decide +kernel
theorem caso4 : f4.correcto := by decide +kernel

theorem cinco (n : ℕ) :
    Cruce (P 65535 (117238+2^54*3^12*n)) (P 279579 (108535+3^46*n)) 54 ∧
    Cruce (P 262143 (200606+2^48*3^11*n)) (P 26863 (146738+3^41*n)) 48 ∧
    Cruce (P 327679 (1437+2^51*3^5*n)) (P 574183 (1182+3^37*n)) 51 ∧
    Cruce (P 458751 (103053+2^59*3^16*n)) (P 98631 (80497+3^53*n)) 59 ∧
    Cruce (P 524287 (66507+2^35*3^11*n)) (P 151023 (60742+3^33*n)) 35 :=
  ⟨f0.general caso0 n,f1.general caso1 n,f2.general caso2 n,
    f3.general caso3 n,f4.general caso4 n⟩

end CodexBCincoCrucesConV
#print axioms CodexBCincoCrucesConV.caso0
#print axioms CodexBCincoCrucesConV.caso1
#print axioms CodexBCincoCrucesConV.caso2
#print axioms CodexBCincoCrucesConV.caso3
#print axioms CodexBCincoCrucesConV.caso4
#print axioms CodexBCincoCrucesConV.cinco
