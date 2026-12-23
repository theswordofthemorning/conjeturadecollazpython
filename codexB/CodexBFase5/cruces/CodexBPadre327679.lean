import CodexBDosVecinos
import CodexBDescartaPorPadre

/- Codex B · Una subfamilia entera del padre 327679 queda como
   mínima en la red de 14 y 28 y pierde por la ventana de 16. -/
namespace CodexBPadre327679
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis CodexBArranque CodexBPrevioDeV CodexBUltimoBrazo
open CodexBTextoDeUves CodexBRestosDeEntrada CodexBCuentaCatorce
set_option maxRecDepth 50000
set_option maxHeartbeats 200000000

def X (n : ℕ) := P 327679 (23+2187*n)
def Y (n : ℕ) := P 34459 (22+2048*n)

theorem padres : 327679∈QuinceMenos.pendientes ∧ 34459∈QuinceMenos.pendientes := by
  decide +kernel

theorem catorce_no : fuente.all (fun r=>decide (iterar 14 r%236196≠110398))=true := by
  decide +kernel

theorem cita (n : ℕ) : iterar 1 (X n) = iterar 12 (Y n) := by
  have a : X n=13893631+2^1*(644972544*n) := by rw [X,P];omega
  have b : Y n=13010587+2^12*(294912*n) := by rw [Y,P];omega
  rw [a,b,(alzar 1 _ _).1,(alzar 12 _ _).1,
      show iterar 1 13893631=20840447 by decide +kernel,
      show iterar 12 13010587=20840447 by decide +kernel,
      show peso 1 13893631=1 by decide,show peso 12 13010587=8 by decide +kernel]
  ring

attribute [local irreducible] T iterar peso QuinceMenos.pendientes fuente
variable {r s x : ℕ}

theorem previo_no (n : ℕ) : ¬previo (X n) := by
  rintro ⟨d,w,f⟩
  cases d with
  | una r s =>
    change CodexBDosExcepciones.Cita r s 14 w (X n) at f
    have g := CodexBIntermedioNecesario.necesario f
    have o := of_decide_eq_true (List.all_eq_true.mp catorce_no r (sube f.1.1 g))
    obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (show 10≤peso 14 r from g.1)
    have l := f.2.2
    rw [CodexBNudoDeV.origen f.1,
      show P r (w/589824)=r+2^14*(36*(w/589824)) by rw [P];ring,
      (alzar _ _ _).1,e,pow_add,V,X,P] at l
    apply o
    rw [show (3:ℕ)^10*3^i*(36*(w/589824))=236196*(9*3^i*(w/589824)) by ring] at l
    omega
  | dos r s =>
    have h := CodexBRestosDeEntrada.largo (r:=r) (s:=s) (x:=w) (y:=X n) f
    rw [show V (X n)%6561=5422 by rw [V,X,P];omega] at h
    exact absurd h (by decide +kernel)

theorem anterior (n : ℕ) : CodexBRedDeOmar.Minima (X n) := by
  apply (CodexBDescartaPorPadre.inmediato ?_).mpr (previo_no n)
  rw [show X n%589824=327679 by rw [X,P];omega]
  decide +kernel

theorem recorta (n : ℕ) : baja (X n) (Y n) := by
  have h (r t : ℕ) (p : Padre r) : viajero (P r t) := by
    unfold viajero
    rwa [(CodexBNudoDeV.dentro p t).2]
  exact ⟨by rw [X,Y,P,P];omega,h _ _ padres.1,h _ _ padres.2,1,by decide,12,by decide,cita n⟩

theorem mejora (n : ℕ) : CodexBRedDeOmar.Minima (X n) ∧ ¬minima (X n) :=
  ⟨anterior n,fun h=>cierto h _ (recorta n)⟩

end CodexBPadre327679
#print axioms CodexBPadre327679.cita
#print axioms CodexBPadre327679.anterior
#print axioms CodexBPadre327679.recorta
#print axioms CodexBPadre327679.mejora
