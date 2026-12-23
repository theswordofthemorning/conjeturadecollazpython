import CodexBPrueba31483

/- Codex B · A y B viven a un bit y cero tritos de sus padres.
   Las tres conexiones son identidades en la fila completa. -/
namespace CodexBDosRectas17
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedDePlazo
open CodexBPrueba31483
set_option maxRecDepth 45000
set_option maxHeartbeats 100000000
variable {n m i : ℕ}

def G (n : ℕ) := 42553+1594323*n

theorem posiciones : 31483∈QuinceMenos.pendientes ∧
    393319∈QuinceMenos.pendientes ∧ 42553∉QuinceMenos.pendientes := by decide +kernel

theorem enA (n : ℕ) : viajero (A n) := by
  rw [viajero,show A n%589824=31483 by rw [A];omega]
  exact posiciones.1

theorem enB (n : ℕ) : viajero (B n) := by
  rw [viajero,show B n%589824=393319 by rw [B];omega]
  exact posiciones.2.1

theorem pasoA (n : ℕ) : iterar 17 (A n)=G n := by
  rw [show A n=31483+2^17*(9*n) by rw [A];ring,(alzar _ _ _).1,
    show iterar 17 31483=42553 by decide +kernel,show peso 17 31483=11 by decide +kernel,G]
  ring

theorem pasoB (n : ℕ) : iterar 17 (B (645+4096*n)) = iterar 5 (B (344+2187*n)) := by
  have a (t : ℕ) : iterar 17 (B t)=1328744+1594323*t := by
    rw [show B t=983143+2^17*(9*t) by rw [B];ring,(alzar _ _ _).1,
       show iterar 17 983143=1328744 by decide +kernel,show peso 17 983143=11 by decide +kernel]
    ring
  have b (t : ℕ) : iterar 5 (B t)=2488583+81*(36864*t) := by
    rw [show B t=983143+2^5*(36864*t) by rw [B];ring,(alzar _ _ _).1,
       show iterar 5 983143=2488583 by decide +kernel,show peso 5 983143=4 by decide +kernel]
  rw [a,b]
  ring

theorem AA (n : ℕ) : G (39158+131072*n)=A (52923+177147*n) := by rw [G,A];omega
theorem AB (n : ℕ) : G (22106+131072*n)=B (29876+177147*n) := by rw [G,B];omega

theorem alto (n : ℕ) : A n<G n ∧ 2*G n<3*A n := by rw [G,A];omega

theorem bajo (n : ℕ) : 5*B (344+2187*n)<3*B (645+4096*n) := by rw [B,B];omega

theorem uneA (h : viajero (G n)) : toca 17 (A n) (G n) :=
  ⟨enA _,h,17,le_rfl,0,by decide,by rw [iterar,pasoA]⟩

theorem sube (n : ℕ) : toca 17 (A (39158+131072*n)) (A (52923+177147*n)) := by
  rw [←AA]
  exact uneA (by rw [AA];exact enA _)

theorem cambia (n : ℕ) : toca 17 (A (22106+131072*n)) (B (29876+177147*n)) := by
  rw [←AB]
  exact uneA (by rw [AB];exact enB _)

theorem baja (n : ℕ) : toca 17 (B (645+4096*n)) (B (344+2187*n)) :=
  ⟨enB _,enB _,17,le_rfl,5,by decide,pasoB n⟩

end CodexBDosRectas17
#print axioms CodexBDosRectas17.sube
#print axioms CodexBDosRectas17.cambia
#print axioms CodexBDosRectas17.baja
#print axioms CodexBDosRectas17.alto
#print axioms CodexBDosRectas17.bajo
