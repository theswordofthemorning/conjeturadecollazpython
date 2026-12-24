import CodexBAvocetasTodaFranjaDeFasesRecibeUnaVisita

/- Codex B · R1707 · Avocetas. Si el índice de la visita alcanza la suma de los dos plazos, se puede retroceder uno de ellos o su suma y encontrar una visita anterior. -/
namespace CodexBAvocetasSiempreSePuedeRetrocederUnoDeLosTresPlazos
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
open CodexBAvocetasLasTresFormasDeVolverAlIntervalo (entra disjuntos uno dos combinado)
open CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos (Regreso espera regla tres opciones unico)
open CodexBAvocetasTodaFranjaDeFasesRecibeUnaVisita (algun_paso semilla)

theorem quita (h : Intervalo α β) (t : j≤ i)
    (l : α<fase i/factor j w) (u : fase i/factor j w≤β) :
    Dentro α β (i-j) := by
  have a : fase i≤factor j w := (div_le_one (positiva ..)).mp (u.trans h.2.2)
  have b : w≤minimo i := by
    rw [fase,factor,factor,div_le_div_iff₀ (by positivity) (by positivity)] at a
    have c : (2:ℚ)^j≤2^i := pow_le_pow_right₀ (by norm_num) t
    have e := (mul_le_mul_of_nonneg_right c (by positivity : (0:ℚ)≤3^w)).trans a
    have f := le_of_mul_le_mul_left e (by positivity)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (by exact_mod_cast f)
  have e : fase i/factor j w=factor (i-j) (minimo i-w) := by
    rw [div_eq_iff (positiva ..).ne',←suma,Nat.sub_add_cancel t,Nat.sub_add_cancel b]
    rfl
  rw [e] at l u
  have f := unica (h.1.trans_lt l) (u.trans h.2.2)
  rw [Dentro,fase,f]
  exact ⟨l,u⟩

theorem anterior (h : Intervalo α β) (z : Ancho α β a r b s)
    (t : Dentro α β i) (g : a+b≤ i) :
    ∃j,0<j ∧ j≤a+b ∧ Dentro α β (i-j) := by
  have v := inferior h
  obtain ⟨p,q⟩ := multiplica z.par
  have u := positiva a r
  have w := zero_lt_one.trans q
  by_cases c : α*factor a r<fase i
  · refine ⟨a,z.par.izquierda,by omega,quita h (by omega) ((lt_div_iff₀ u).mpr c) ?_⟩
    exact (div_le_iff₀ u).mpr (t.2.trans (le_mul_of_one_le_right (v.trans h.2.1).le p.le))
  by_cases e : fase i*inverso b s≤β
  · refine ⟨b,z.par.derecha,by omega,quita h (w:=s) (by omega) ?_ ?_⟩
    · rw [div_eq_mul_inv]
      exact t.1.trans_le (le_mul_of_one_le_right (v.trans t.1).le q.le)
    rw [div_eq_mul_inv]
    exact e
  have f : fase i/factor (a+b) (r+s)=fase i*inverso b s/factor a r := by
    rw [suma,inverso,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring
  refine ⟨a+b,by have := z.par.izquierda;omega,le_rfl,quita h (w:=r+s) g ?_ ?_⟩
  · rw [f,lt_div_iff₀ u,mul_comm α]
    exact ((lt_div_iff₀ v).mp z.sube).trans (lt_of_not_ge e)
  rw [f,div_le_iff₀ u]
  have y := mul_le_mul_of_nonneg_right (le_of_not_gt c) w.le
  rw [mul_right_comm α,mul_comm α] at y
  exact y.trans (mul_le_mul_of_nonneg_right ((lt_div_iff₀ v).mp z.baja).le u.le)

end CodexBAvocetasSiempreSePuedeRetrocederUnoDeLosTresPlazos
#print axioms CodexBAvocetasSiempreSePuedeRetrocederUnoDeLosTresPlazos.quita
#print axioms CodexBAvocetasSiempreSePuedeRetrocederUnoDeLosTresPlazos.anterior
