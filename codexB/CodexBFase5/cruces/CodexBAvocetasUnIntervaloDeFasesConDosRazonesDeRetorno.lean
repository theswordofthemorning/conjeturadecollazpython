import CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas

/- Codex B · R1702 · Avocetas. Para dos visitas al mismo intervalo, el cociente de sus fases es estrictamente menor que la amplitud, también al intercambiar las visitas. -/
namespace CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
variable {a b c d e f g h i j k l m n p q r s t u v w A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
variable {x y z α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase positiva suma veces multiplica rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica llega cambia diferente)
open CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos (producto primera segunda hay_giro)
open CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos (cota_simple bajos tope_uno tope_dos)
open CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo (Ajuste corto consigue)
open CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas (subida bajada corta)

def Intervalo (α β : ℚ) := (1:ℚ)/3≤α ∧ α<β ∧ β≤1
def Dentro (α β : ℚ) (i : ℕ) := α<fase i ∧ fase i≤β
def Ancho (α β : ℚ) (a r b s : ℕ) := Ajuste (β/α) a r b s

theorem inferior (h : Intervalo α β) : 0<α :=
  lt_of_lt_of_le (by norm_num) h.1

theorem superior (h : Intervalo α β) : ∃a r b s,Ancho α β a r b s := by
  apply consigue
  · rw [lt_div_iff₀ (inferior h),one_mul]
    exact h.2.1
  rw [div_le_iff₀ (inferior h)]
  linarith only [h.1,h.2.2]

theorem cabe (h : Intervalo α β) (x₁ : α<x) (x₂ : x*y≤β) : y<β/α := by
  have a := inferior h
  have b := a.trans x₁
  have c : 0<β/α := div_pos (a.trans h.2.1) a
  exact (mul_lt_mul_iff_right₀ b).mp (x₂.trans_lt (by
    have u := mul_lt_mul_of_pos_right x₁ c
    rw [mul_div_cancel₀ _ a.ne'] at u
    exact u))

end CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno
#print axioms CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno.inferior
#print axioms CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno.superior
#print axioms CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno.cabe
