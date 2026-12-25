import CodexBAvocetasElIntervaloPasaAlNucleo

/- Codex B · R2142 · Avocetas. Cinco entradas, una por cada resto
módulo nueve de los padres. En cada una bastan tres instrucciones
afines con los mismos relojes uno y ochenta y cinco. -/
namespace CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad (Rango)

def ficha : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (2709179431049452604458977,2703528208075639555474415,15598736950631684085673627,28493945693187728615872839)
  | 1 => (7601263117159057858713475,7585407233910657785207111,20480615976466702315406319,33375824719022746845605531)
  | 2 => (1656473286451202406043347,1653017959799665546762567,14548226702355710076961775,27443435444911754607160987)
  | 3 => (9759114913648101204335793,9738757851368647116200263,22633966593924691646399471,35529175336480736176598683)
  | _ => (10469093186673458842712389,10447255142558159797579419,23342463885114204327778631,36237672627670248857977839)

def origen (i : ℕ) := (ficha i).1
def semilla (i r : ℕ) :=
  if r=0 then (ficha i).2.1 else if r=1 then (ficha i).2.2.1 else (ficha i).2.2.2
def X (i t : ℕ) := origen i+modulo 1 52*t
def Y (i t : ℕ) := semilla i (t%3)+2^85*(t/3)

set_option maxHeartbeats 16000000
set_option maxRecDepth 32768

variable {i r : ℕ}

theorem datos (a : i<5) : borde 99<origen i ∧ borde 98<origen i ∧
    borde 84<origen i ∧ borde 83<origen i ∧ origen i%2=1 ∧
    origen i ≤ iterar 1 (origen i) := by
  interval_cases i <;> decide +kernel

theorem rango : Rango 82 52 := by
  unfold Rango
  decide +kernel

theorem tabla (a : i<5) (l : r<3) :
    0<semilla i r ∧ semilla i r<X i r ∧ peso 85 (semilla i r)=54 ∧
    peso 1 (X i r)=1 ∧ iterar 85 (semilla i r)=iterar 1 (X i r) := by
  interval_cases i <;> interval_cases r <;> decide +kernel

theorem paso (i r q : ℕ) : X i (r+3*q)=X i r+modulo 1 53*q := by
  rw [X,X,modulo,modulo,show (3:ℕ)^53=3^52*3 by decide]
  ring

attribute [local irreducible] Salidas.iterar Reinicios.peso

theorem fila (a : i<5) (l : r<3) (q : ℕ) :
    let y := semilla i r+2^85*q
    0<y ∧ y<X i (r+3*q) ∧ iterar 85 y=iterar 1 (X i (r+3*q)) := by
  obtain ⟨p,b,f,w,e⟩ := tabla a l
  dsimp only
  rw [paso]
  refine ⟨by omega,Nat.add_lt_add_of_lt_of_le b
    (Nat.mul_le_mul_right q (by decide +kernel : 2^85≤modulo 1 53)),?_⟩
  rw [modulo,mul_assoc,(alzar ..).1,(alzar ..).1,e,f,w,←mul_assoc,←pow_add]

theorem todos (a : i<5) (t : ℕ) :
    0<Y i t ∧ Y i t<X i t ∧ iterar 85 (Y i t)=iterar 1 (X i t) := by
  have z := fila a (Nat.mod_lt t (by decide : 0<3)) (t/3)
  rw [Nat.mod_add_div] at z
  exact z

theorem filas (i u c r q : ℕ) :
    Y i (u+c*(r+3*q))=Y i (u+c*r)+(2^85*c)*q := by
  have e : u+c*(r+3*q)=(u+c*r)+3*(c*q) := by ring
  rw [e,Y,Y,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide)]
  ring

end CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes
#print axioms CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes.datos
#print axioms CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes.rango
#print axioms CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes.tabla
#print axioms CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes.paso
#print axioms CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes.fila
#print axioms CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes.todos
#print axioms CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes.filas
