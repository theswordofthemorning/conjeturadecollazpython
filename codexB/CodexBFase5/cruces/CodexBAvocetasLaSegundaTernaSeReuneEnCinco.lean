import CodexBAvocetasDosSubprogresionesSiempreDejanUnResto
import CodexBAvocetasTresReglasYUnMismoParDeRelojes

/- Codex B · R2139 · Avocetas. Una segunda terna usa sólo cinco
bits. Sus tres reglas cubren toda la progresión con una diferencia
de treinta y ocho pasos y conservan la igualdad tras fijar más bits. -/
namespace CodexBAvocetasLaSegundaTernaSeReuneEnCinco
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Todos)

def base : ℕ := 2964864607611
def X (t : ℕ) := base+modulo 5 23*t
def semilla (r : ℕ) : ℕ :=
  if r=0 then 2885589757595 else if r=1 then 5817620764999 else 8749651772399
def Y (t : ℕ) := semilla (t%3)+2^43*(t/3)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem tabla {r : ℕ} (l : r<3) :
    0<semilla r ∧ semilla r<X r ∧ peso 43 (semilla r)=28 ∧ peso 5 (X r)=4 ∧
      iterar 43 (semilla r)=iterar 5 (X r) := by
  interval_cases r <;> decide +kernel

theorem paso (r q : ℕ) : X (r+3*q) = X r+modulo 5 24*q := by
  rw [X,X,modulo,modulo,show (3:ℕ)^24=3^23*3 by decide]
  ring

attribute [local irreducible] Salidas.iterar Reinicios.peso

theorem fila {r : ℕ} (l : r<3) (q : ℕ) :
    let y := semilla r+2^43*q
    0<y ∧ y<X (r+3*q) ∧ iterar 43 y=iterar 5 (X (r+3*q)) := by
  obtain ⟨p,a,f,w,e⟩ := tabla l
  dsimp only
  rw [paso]
  refine ⟨by omega,Nat.add_lt_add_of_lt_of_le a
    (Nat.mul_le_mul_right q (by decide +kernel : 2^43≤modulo 5 24)),?_⟩
  rw [modulo,mul_assoc,(alzar ..).1,(alzar ..).1,e,f,w,←mul_assoc,←pow_add]

theorem todos (t : ℕ) :
    0<Y t ∧ Y t<X t ∧ iterar 43 (Y t)=iterar 5 (X t) := by
  have z := fila (Nat.mod_lt t (by decide : 0<3)) (t/3)
  rw [Nat.mod_add_div] at z
  exact z

theorem desplaza (a t : ℕ) :
    X a+modulo 16 23*t=X (a+2048*t) := by
  unfold X modulo
  ring

theorem cada_padre (a : ℕ) : Todos (X a) 16 23 := by
  intro t
  rw [desplaza]
  exact ⟨43,5,by decide,43,le_rfl,_,(todos (a+2048*t)).2⟩

theorem cada_fila (a r q : ℕ) :
    Y (a+2048*(r+3*q))=Y (a+2048*r)+2^54*q := by
  have e : a+2048*(r+3*q)=(a+2048*r)+3*(2048*q) := by ring
  rw [e,Y,Y,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide)]
  ring

end CodexBAvocetasLaSegundaTernaSeReuneEnCinco
#print axioms CodexBAvocetasLaSegundaTernaSeReuneEnCinco.tabla
#print axioms CodexBAvocetasLaSegundaTernaSeReuneEnCinco.paso
#print axioms CodexBAvocetasLaSegundaTernaSeReuneEnCinco.fila
#print axioms CodexBAvocetasLaSegundaTernaSeReuneEnCinco.todos
#print axioms CodexBAvocetasLaSegundaTernaSeReuneEnCinco.desplaza
#print axioms CodexBAvocetasLaSegundaTernaSeReuneEnCinco.cada_padre
#print axioms CodexBAvocetasLaSegundaTernaSeReuneEnCinco.cada_fila
