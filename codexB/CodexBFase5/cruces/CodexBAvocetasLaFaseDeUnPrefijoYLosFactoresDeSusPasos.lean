import CodexBAvocetasCatorcePesosBastanParaContarUnIntervaloDeFechas

/- Codex B · R1696 · Avocetas. El cociente entre dos fases es una potencia de dos dividida por una de tres. Se normaliza en el intervalo abierto en un tercio y cerrado en uno. -/
namespace CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
variable {a b c d e f g h i j k l m n p q r s t u v w A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
variable {x y z α β γ δ η θ μ ν ω : ℚ}

def factor (a b : ℕ) : ℚ := 2^a/3^b
def inverso (a b : ℕ) : ℚ := (factor a b)⁻¹
def fase (i : ℕ) := factor i (minimo i)

theorem positiva (i w : ℕ) : 0<factor i w := by unfold factor;positivity

theorem suma (i j w v : ℕ) : factor (i+j) (w+v)=factor i w*factor j v := by
  rw [factor,factor,factor,pow_add,pow_add,div_mul_div_comm]

theorem veces (d w n : ℕ) : factor (d*n) (w*n)=factor d w^n := by
  rw [factor,factor,pow_mul,pow_mul,div_pow]

theorem multiplica (p : Par a r b s) :
    1<factor a r ∧ 1< inverso b s := by
  constructor
  · rw [factor,lt_div_iff₀ (by positivity),one_mul]
    exact_mod_cast p.debajo
  rw [inverso,one_lt_inv₀ (positiva ..),factor,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast p.encima

theorem rango (i : ℕ) : 1/3<fase i ∧ fase i≤1 := by
  unfold fase factor
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
    exact_mod_cast estricto i
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast piso i

end CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos
#print axioms CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.positiva
#print axioms CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.suma
#print axioms CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.veces
#print axioms CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.multiplica
#print axioms CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.rango
