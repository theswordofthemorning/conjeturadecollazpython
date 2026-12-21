import UnSigno

/- A cada continuación le corresponden sucesivos indicadores de supervivencia
   al subir un tramo inicial de controles. Una retirada anterior de longitud r
   impide emitir avisos positivos posteriores a r. En 0 no hay retirada. -/
namespace EscalonInterior
open Salidas Reinicios UnSigno

def sucesivos (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => sucesivos f i+(f i-f (i+1))

theorem suma (f : Nat → Nat) (mono : ∀ i, f (i+1) ≤ f i) (m : Nat) :
    sucesivos f m+f m=f 0 := by
  induction m with
  | zero => simp [sucesivos]
  | succ m ih =>
    rw [sucesivos]
    have := mono m
    omega

def avisos (f : Nat → Nat) (u r : Nat) :=
  if r=0 then sucesivos f u else
  sucesivos f (min u r) - (f 0 - f (min u r))

def extremo (f : Nat → Nat) (u r : Nat) :=
  let d:=f 0-f u
  if 0<r ∧ r≤u then 0 else d-(if u<r then d else 0)

theorem cuadran (f : Nat → Nat) (mono : ∀ i, f (i+1) ≤ f i) (u r : Nat) :
    avisos f u r = extremo f u r ∧
    extremo f u r = if r=0 then f 0-f u else 0 := by
  have a:=suma f mono u
  have b:=suma f mono (min u r)
  unfold avisos extremo
  dsimp
  split <;> split <;> (try split) <;> omega

def x (q : Nat) := 1853030399+2^37*q
def y (q : Nat) := 1252207855+92876046336*q

set_option maxRecDepth 5000 in
theorem familia (q : Nat) :
    0<y q ∧ y q<x q ∧ iterar 19 (y q)=izquierda (iterar 37 (x q)) := by
  have p : iterar 37 1853030399=34270885610 ∧ peso 37 1853030399=26 ∧
      iterar 19 1252207855=11423628536 ∧ peso 19 1252207855=14 := by decide +kernel
  have t := (alzar 19 1252207855 (177147*q)).1
  rw [←Nat.mul_assoc,p.2.2.1,p.2.2.2,←Nat.mul_assoc] at t
  unfold y x izquierda
  rw [show 92876046336=2^19*177147 by decide,t,(alzar 37 _ _).1,p.1,p.2.1]
  omega

theorem cubre {q i : Nat} (h : signo (iterar 37 (x q)) i 0) : socio (x q) := by
  obtain ⟨p,m,e⟩:=familia q
  exact aprovechar h ⟨y q,p,m,19,e⟩

theorem peor (q : Nat) :
    x (2+9*q) = 262143+589824*(469175+2^21*q) := by
  unfold x
  omega

#print axioms suma
#print axioms cuadran
#print axioms familia
#print axioms cubre
#print axioms peor
end EscalonInterior
