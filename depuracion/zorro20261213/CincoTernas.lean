/- Las cinco clases pendientes que admiten terna sin F en IPP.
   La misma terna se extiende a los nueve índices del resto binario. -/
import EjemplosArbol
namespace RamaImpar.Dos
open Salidas Reinicios
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000

def base (d : Nat) := 48127+524288*d

theorem ladoIzq (d : Nat) :
    iterar 3 (43363+472392*d)=48784+531441*d ∧ peso 3 (43363+472392*d)=2 := by
  rw [show 472392*d=2^3*(59049*d) by omega,(alzar 3 _ _).1,(alzar 3 _ _).2,
      show iterar 3 43363=48784 by decide,show peso 3 43363=2 by decide]
  constructor <;> omega

theorem ladoDer (d : Nat) :
    iterar 17 (36095+393216*d)=439064+4782969*d ∧ peso 17 (36095+393216*d)=13 := by
  rw [show 393216*d=2^17*(3*d) by omega,(alzar 17 _ _).1,(alzar 17 _ _).2,
      show iterar 17 36095=439064 by decide,show peso 17 36095=13 by decide]
  constructor <;> omega

theorem alturaBase (d : Nat) :
    iterar 19 (base d)=146354+1594323*d ∧ peso 19 (base d)=13 := by
  unfold base
  rw [show 524288=2^19 by decide,(alzar 19 _ _).1,(alzar 19 _ _).2,
      show iterar 19 48127=146354 by decide,show peso 19 48127=13 by decide]
  constructor <;> omega

theorem ternaBase (d : Nat) : HayDos (base d) 19 := by
  refine ⟨48785+531441*d,?_,⟨43363+472392*d,3,by omega,?_,?_⟩,
    ⟨36095+393216*d,17,by omega,?_,?_⟩⟩
  · rw [(alturaBase d).1]; omega
  · unfold base; omega
  · unfold Alcanza
    rw [(ladoIzq d).1,(ladoIzq d).2,(alturaBase d).2]
    exact ⟨by omega,by decide,by decide⟩
  · unfold base; omega
  · unfold Alcanza
    rw [(ladoDer d).1,(ladoDer d).2,(alturaBase d).2]
    exact ⟨by omega,by decide,by decide⟩

def Cinco (d : Nat) := d=1 ∨ d=3 ∨ d=4 ∨ d=6 ∨ d=7

theorem sinArbolCinco {d : Nat} (a : Cinco d) : ¬Uniforme (base d) 19 := by
  rcases a with rfl|rfl|rfl|rfl|rfl
  · rw [decideArbol (K:=16) (r:=29678) (by decide) (ternaBase 1)
        (by decide +kernel) (by decide +kernel)]
    exact soloIdentidad (by decide) (by decide +kernel)
  · rw [decideArbol (K:=16) (r:=22396) (by decide) (ternaBase 3)
        (by decide +kernel) (by decide +kernel)]
    exact soloIdentidad (by decide) (by decide +kernel)
  · rw [decideArbol (K:=16) (r:=51523) (by decide) (ternaBase 4)
        (by decide +kernel) (by decide +kernel)]
    exact soloIdentidad (by decide) (by decide +kernel)
  · rw [decideArbol (K:=16) (r:=44241) (by decide) (ternaBase 6)
        (by decide +kernel) (by decide +kernel)]
    exact soloIdentidad (by decide) (by decide +kernel)
  · rw [decideArbol (K:=16) (r:=7832) (by decide) (ternaBase 7)
        (by decide +kernel) (by decide +kernel)]
    exact soloIdentidad (by decide) (by decide +kernel)

theorem esperaCinco {d t a z : Nat} (p : Cinco d)
    (e : iterar 19 (base d+9*2^19*t)+1=2^a*(3*z)) (o : z%2=1) (i : Nat) :
    Directa (base d+9*2^19*t) (19+i) ↔ a+2≤i := by
  rw [fechaUniversal (by unfold base; omega) (ternaBase d) (sinArbolCinco p) e o]
  refine ⟨?_,Or.inl⟩
  rintro (b|⟨rfl,h,_,c⟩)
  · exact b
  have u := unos e
  rw [←Salidas.sumar] at u
  have g : (3^a*(3*z))%2=1 := by rw [Nat.mul_mod,imparTres]; omega
  rw [(AlturaVecinas.ultimo (19+a) _).2,show iterar (19+a) (base d+9*2^19*t)%2=0 by omega,
      Nat.add_zero,sumaPesos,pesoUnos (show 2^a ∣ iterar 19 (base d+9*2^19*t)+1 from ⟨_,e⟩),
      (alzarNueve 19 _ _).2,(alturaBase d).2] at c
  rcases show a=0 ∨ a=1 by omega with rfl|rfl <;> omega

#print axioms ternaBase
#print axioms sinArbolCinco
#print axioms esperaCinco
end RamaImpar.Dos

namespace RamaImpar.Dos
open Salidas Reinicios
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000

theorem cuatroRestantes {d : Nat} (l : d<9) (h : ¬Cinco d) (t : Nat) :
    Directa (base d+9*2^19*t) 19 := by
  apply subeF (by unfold base; omega)
  unfold Cinco at h
  apply daDirecta
  rcases show d=0 ∨ d=2 ∨ d=5 ∨ d=8 by omega with rfl|rfl|rfl|rfl
  · refine ⟨42779,22,by decide,by decide,?_⟩
    unfold Alcanza
    decide +kernel
  · refine ⟨974847,22,by decide,by decide,?_⟩
    unfold Alcanza
    decide +kernel
  · refine ⟨1779711,20,by decide,by decide,?_⟩
    unfold Alcanza
    decide +kernel
  · refine ⟨2828287,20,by decide,by decide,?_⟩
    unfold Alcanza
    decide +kernel

#print axioms cuatroRestantes
end RamaImpar.Dos
