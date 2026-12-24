import CodexBAvocetasUnaSolaNormalizacionEnCadaFecha

/- Codex B · R1698 · Avocetas. El determinante da P elevado a la fecha opuesta por Q elevado a la otra igual a tres. En cada actualización el producto de las dos nuevas razones es la mayor de las antiguas. -/
namespace CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
variable {a b c d e f g h i j k l m n p q r s t u v w A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
variable {x y z α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase positiva suma veces multiplica rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica llega cambia diferente)

theorem producto (h : Par a r b s) :
    factor a r^b*inverso b s^a=3 := by
  rw [inverso,inv_pow,←veces,←veces,mul_comm s a,h.unidad,mul_comm r b,mul_comm b a]
  unfold factor
  rw [pow_succ]
  field_simp

theorem primera (a r b s : ℕ) :
    factor (a+b) (r+s)*inverso b s=factor a r := by
  rw [suma,inverso,mul_inv_cancel_right₀ (positiva b s).ne']

theorem segunda (a r b s : ℕ) :
    factor a r*inverso (a+b) (r+s)=inverso b s := by
  rw [inverso,inverso,suma,mul_inv,←mul_assoc,mul_inv_cancel₀ (positiva a r).ne',one_mul]

theorem hay_giro (h : Par a r b s) (t : ω≤factor a r ∨ ω≤ inverso b s) :
    ∃c u d v,Par c u d v ∧ a+b<c+d ∧ ω≤factor c u*inverso d v := by
  have f := h.izquierda
  have g := h.derecha
  rcases paso h with l|l
  · refine ⟨_,_,_,_,l,by omega,?_⟩
    have z := (multiplica l).1
    have r₁ := mul_lt_mul_of_pos_right z (show 0< inverso b s from
      lt_trans zero_lt_one (multiplica h).2)
    rw [one_mul,primera] at r₁
    rw [primera]
    exact t.elim id (fun e=>e.trans r₁.le)
  refine ⟨_,_,_,_,l,by omega,?_⟩
  have z := (multiplica l).2
  have r₁ := mul_lt_mul_of_pos_left z (positiva a r)
  rw [mul_one,segunda] at r₁
  rw [segunda]
  exact t.elim (fun e=>e.trans r₁.le) id

end CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos
#print axioms CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos.producto
#print axioms CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos.primera
#print axioms CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos.segunda
#print axioms CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos.hay_giro
