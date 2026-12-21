import UnSigno

/- Codex B. Un solo visitante explícito a la izquierda para cada t.
   Los dos recuentos globales se declaran como hipótesis externas. -/
namespace CodexB176379
open Salidas Reinicios UnSigno

def padre (t : Nat) := 176379 + 589824*t
def socioIzquierdo (t : Nat) := 111615 + 373248*t

theorem sitios (t : Nat) :
    iterar 16 (padre t)=12872681+43046721*t ∧
    iterar 9 (socioIzquierdo t)=4290893+14348907*t := by
  have a := (alzar 16 176379 (9*t)).1
  have b := (alzar 9 111615 (729*t)).1
  rw [←Nat.mul_assoc,show 2^16 * 9=589824 by decide,
    show iterar 16 176379=12872681 by decide +kernel,
    show peso 16 176379=14 by decide +kernel,←Nat.mul_assoc] at a
  rw [←Nat.mul_assoc,show 2^9 * 729=373248 by decide,
    show iterar 9 111615=4290893 by decide +kernel,
    show peso 9 111615=9 by decide +kernel,←Nat.mul_assoc] at b
  exact ⟨a,b⟩

theorem izquierda_fija (t : Nat) :
    0<socioIzquierdo t ∧ socioIzquierdo t<padre t ∧
    iterar 9 (socioIzquierdo t)=izquierda (iterar 16 (padre t)) := by
  rw [(sitios t).1,(sitios t).2]
  unfold socioIzquierdo padre izquierda
  omega

theorem basta (t : Nat)
    (h : visita (padre t) (iterar 16 (padre t)) ∨
      visita (padre t) (derecha (iterar 16 (padre t)))) : socio (padre t) := by
  rcases h with h|h
  · obtain ⟨y,a,b,d,e⟩ := h
    exact ⟨y,a,b,16,d,e.symm⟩
  have a := izquierda_fija t
  apply ambos _ ⟨socioIzquierdo t,a.1,a.2.1,9,a.2.2⟩ h
  rw [(sitios t).1]
  omega

def binarias : Nat :=
  2390177671364180555442008536685327814921116094479781950019347827373231674919207303415529865072540951175352
def columnas : Nat := 3846605
def total : Nat := 2^373*3^14

theorem umbral {pendientes : Nat} (h : pendientes ≤ binarias*columnas) :
    10000000*pendientes < total ∧
    99999990008703*total < 100000000000000*(total-pendientes) := by
  have a : 10000000*(binarias*columnas)<total := by decide +kernel
  have b : 99999990008703*total < 100000000000000*(total-binarias*columnas) := by
    decide +kernel
  omega

#print axioms sitios
#print axioms izquierda_fija
#print axioms basta
#print axioms umbral
end CodexB176379
