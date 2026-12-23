import CodexBPasos27
import CodexBRectaFisica

/- Codex B · Las dos reglas dan la misma vuelta exacta de diez pasos
   en todos los miembros, incluido el 27 inicial. -/
namespace CodexBVuelta27
open Salidas CodexBFila CodexBCima CodexBRecorrido CodexBRectas CodexBBarrera27
open CodexBPasos27 CodexBLimiteL CodexBLeyVuelta CodexBPeriodoPrecio
variable {x i t : ℕ}

theorem fisica (t : ℕ) (l : i≤10) :
    L^[i] (valor inicio t)=valor (nombre i) t := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    exact (CodexBPasos27.pasos t i (by omega)).2.2

theorem centro (t : ℕ) (l : i≤10) :
    limite^[i] (valor inicio t)=valor (nombre i) t :=
  CodexBRectaFisica.misma (u:=inicio.paso) (x:=inicio.base)
    (y:=(nombre i).base) (v:=(nombre i).paso) (by decide +kernel)
    (fun t=>fisica t l) t

theorem cimas (t : ℕ) (l : i<10) :
    cima (L^[i] (valor inicio t))=valor (altura i) t := by
  rw [fisica t l.le]
  exact (CodexBPasos27.pasos t i l).2.1

theorem menor (t : ℕ) (m : 0 < i) (l : i<10) :
    valor inicio t<valor (nombre i) t := by
  apply estricto
  interval_cases i <;> decide +kernel

theorem periodo (t : ℕ) : Periodo (valor inicio t) 10 ∧ Exacto (valor inicio t) 10 := by
  constructor
  · exact ⟨by decide,fisica t le_rfl,fun i m l=>by rw [fisica t l.le];exact (menor t m l).ne'⟩
  exact ⟨by decide,centro t le_rfl,fun i m l=>by rw [centro t l.le];exact (menor t m l).ne'⟩

theorem padre (t : ℕ) :
    valor inicio t=27+589824*(2^43*3^15*t) ∧ valor inicio t%589824=27 := by
  have u : inicio.paso=589824*(2^43*3^15) := by decide +kernel
  unfold valor
  rw [u,mul_assoc]
  change 27+_=27+_ ∧ (27+589824*(2^43*3^15*t))%589824=27
  exact ⟨rfl,by omega⟩

end CodexBVuelta27

#print axioms CodexBVuelta27.fisica
#print axioms CodexBVuelta27.centro
#print axioms CodexBVuelta27.cimas
#print axioms CodexBVuelta27.periodo
#print axioms CodexBVuelta27.padre
