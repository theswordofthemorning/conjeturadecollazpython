import CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos

/- Codex B · R1704 · Avocetas. Si la fase puede subir, vuelve al primer plazo. Si puede bajar, vuelve al segundo. En el intervalo entre ambas posibilidades vuelve al combinar los dos. -/
namespace CodexBAvocetasLasTresFormasDeVolverAlIntervalo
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
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho superior inferior cabe)
open CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos (adelante atras antes)

theorem entra (h : Intervalo α β) (l : α<fase i*factor j w)
    (u : fase i*factor j w≤β) : Dentro α β (i+j) := by
  rw [Dentro,llega (h.1.trans_lt l) (u.trans h.2.2)]
  exact ⟨l,u⟩

theorem disjuntos (h : Intervalo α β) (z : Ancho α β a r b s)
    (g : fase i*factor a r≤β) : fase i≤α*inverso b s := by
  have u := (div_le_iff₀ (inferior h)).mp z.ambos
  rw [mul_comm _ α,mul_comm (factor a r),←mul_assoc] at u
  exact (mul_le_mul_iff_left₀ (positiva a r)).mp (g.trans u)

theorem uno (h : Intervalo α β) (z : Ancho α β a r b s) (t : Dentro α β i)
    (g : fase i*factor a r≤β) : Dentro α β (i+a) := by
  have p := (multiplica z.par).1
  refine entra h (w:=r) ?_ g
  exact t.1.trans (lt_mul_of_one_lt_right ((inferior h).trans t.1) p)

theorem dos (h : Intervalo α β) (z : Ancho α β a r b s) (t : Dentro α β i)
    (g : α*inverso b s<fase i) : Dentro α β (i+b) := by
  have q := (multiplica z.par).2
  have e := zero_lt_one.trans q
  refine entra h (w:=s) ?_ ?_
  · have l := (lt_div_iff₀ e).mpr g
    rwa [div_eq_mul_inv,inverso,inv_inv] at l
  have w := le_of_lt (lt_mul_of_one_lt_right ((inferior h).trans h.2.1) q)
  have l := (div_le_iff₀ e).mpr (t.2.trans w)
  rwa [div_eq_mul_inv,inverso,inv_inv] at l

theorem combinado (h : Intervalo α β) (z : Ancho α β a r b s)
    (g : β<fase i*factor a r) (l : fase i≤α*inverso b s) :
    Dentro α β (i+(a+b)) := by
  have v := inferior h
  have p := positiva a r
  have q := zero_lt_one.trans (multiplica z.par).2
  have y := (lt_div_iff₀ v).mp z.sube
  have w := (lt_div_iff₀ v).mp z.baja
  have f : fase i*factor (a+b) (r+s)=fase i*factor a r/inverso b s := by
    rw [suma,←mul_assoc,div_eq_mul_inv,inverso,inv_inv]
  refine entra h (w:=r+s) ?_ ?_
  · rw [f,lt_div_iff₀ q,mul_comm α]
    exact w.trans g
  rw [f,div_le_iff₀ q]
  have e := mul_le_mul_of_nonneg_right l p.le
  rw [mul_right_comm α,mul_comm α] at e
  exact e.trans (mul_le_mul_of_nonneg_right y.le q.le)

end CodexBAvocetasLasTresFormasDeVolverAlIntervalo
#print axioms CodexBAvocetasLasTresFormasDeVolverAlIntervalo.entra
#print axioms CodexBAvocetasLasTresFormasDeVolverAlIntervalo.disjuntos
#print axioms CodexBAvocetasLasTresFormasDeVolverAlIntervalo.uno
#print axioms CodexBAvocetasLasTresFormasDeVolverAlIntervalo.dos
#print axioms CodexBAvocetasLasTresFormasDeVolverAlIntervalo.combinado
