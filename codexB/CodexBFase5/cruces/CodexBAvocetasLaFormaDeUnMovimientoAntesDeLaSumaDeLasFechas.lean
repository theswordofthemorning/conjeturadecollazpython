import CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo

/- Codex B · R1701 · Avocetas. Antes de la suma de los dos plazos, una razón ascendente contiene el primer factor y una descendente contiene el segundo al invertirla. -/
namespace CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas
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

theorem subida (h : Par a r b s) (l : j<a+b) (g : 3^w<2^j) :
    ∃A B,j+b*B=a*(A+1) ∧ factor j w=factor a r^(A+1)*inverso b s^B := by
  obtain ⟨A,B,c,e⟩ := resta_izq h l g
  refine ⟨A,B,c,?_⟩
  have z : factor j w*factor b s^B=factor a r^(A+1) := by
    rw [←veces,←suma,c,e,veces]
  rw [inverso,inv_pow,←z,mul_inv_cancel_right₀ (pow_pos (positiva b s) B).ne']

theorem bajada (h : Par a r b s) (l : j<a+b) (g : 2^j<3^w) :
    ∃A B,j+a*B=b*(A+1) ∧ inverso j w=inverso b s^(A+1)*factor a r^B := by
  obtain ⟨A,B,c,e⟩ := resta_der h l g
  refine ⟨A,B,c,?_⟩
  have z : factor j w*factor a r^B=factor b s^(A+1) := by
    rw [←veces,←suma,c,e,veces]
  rw [inverso,inverso,inv_pow,←z,mul_inv,mul_assoc,
     inv_mul_cancel₀ (pow_pos (positiva a r) B).ne',mul_one]

theorem corta (p : 1<x) (q : 1<y) (l : x^(A+1)*y^B<x*y) :
    B=0 ∧ x≤x^(A+1)*y^B := by
  have a : x≤x^(A+1) := by
    simpa using pow_le_pow_right₀ p.le (show 1≤A+1 by omega)
  have b := zero_lt_one.trans p
  have c := zero_lt_one.trans q
  have z : B=0 := by
    by_contra h
    have r : y≤y^B := by
      simpa using pow_le_pow_right₀ q.le (show 1≤B by omega)
    exact l.not_ge (mul_le_mul a r c.le (b.trans_le a).le)
  exact ⟨z,by simpa [z] using a⟩

end CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas
#print axioms CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas.subida
#print axioms CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas.bajada
#print axioms CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas.corta
