import CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza

/- Codex B · R1714 · Avocetas. El período de espera máximo es el menor largo que garantiza visita en cada bloque, incluso al contar desde el primer índice. -/
namespace CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque
open CodexBAvocetasDosFraccionesConsecutivas (Par inicio paso)
open CodexBAvocetasRestarLosDosExtremos (resta_izq resta_der)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono minimo_le)
variable {a b c d e f g h i j k l m n p q r s t u v w A B C D E F G H I J K L M N P Q R S U V W X Y Z : ℕ}
variable {x y z α β γ δ η θ μ ν ω : ℚ}
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor inverso fase positiva suma veces multiplica rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica llega cambia diferente)
open CodexBAvocetasLaIdentidadQueControlaElTamanoDeLosDosPasos (producto segunda hay_giro)
open CodexBAvocetasSiUnaFraccionEsGrandeLosDosDenominadoresSonPequenos (cota_simple bajos tope_uno tope_dos)
open CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo (Ajuste corto consigue)
open CodexBAvocetasLaFormaDeUnMovimientoAntesDeLaSumaDeLasFechas (subida bajada corta)
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo Dentro Ancho superior inferior cabe)
open CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos (adelante atras antes)
open CodexBAvocetasLasTresFormasDeVolverAlIntervalo (entra disjuntos uno dos combinado)
open CodexBAvocetasElPrimerRegresoSeEligeEntreTresPlazos (Regreso espera regla tres opciones unico)
open CodexBAvocetasTodaFranjaDeFasesRecibeUnaVisita (algun_paso semilla)
open CodexBAvocetasSiempreSePuedeRetrocederUnoDeLosTresPlazos (quita anterior)
open CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial (inicial cubre frecuente)
open CodexBAvocetasLasTresFranjasQueDeterminanLaEspera (Bandas bandas entre)
open CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados (Repite veces_en primera ultima centro)
open CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza (techo mayor alcanza necesario)

theorem vuelve (h : Intervalo α β) (z : Ancho α β a r b s)
    (t : Dentro α β i) (g : techo α β a r b s≤ i) :
    ∃j,0<j ∧ j≤techo α β a r b s ∧ Dentro α β (i-j) := by
  unfold techo at g ⊢
  split_ifs at g ⊢
  · exact anterior h z t g
  next e =>
    have v := inferior h
    obtain ⟨p,q⟩ := multiplica z.par
    have u := positiva a r
    by_cases c : α*factor a r<fase i
    · refine ⟨a,z.par.izquierda,le_max_left ..,quita h (by omega) ((lt_div_iff₀ u).mpr c) ?_⟩
      exact (div_le_iff₀ u).mpr (t.2.trans (le_mul_of_one_le_right (v.trans h.2.1).le p.le))
    have l : fase i*inverso b s≤β := by
      have y := mul_le_mul_of_nonneg_right (le_of_not_gt c) (zero_lt_one.trans q).le
      have u₁ := (le_div_iff₀ v).mp (le_of_not_gt e)
      rw [mul_comm _ α,←mul_assoc] at u₁
      exact y.trans u₁
    refine ⟨b,z.par.derecha,le_max_right ..,quita h (w:=s) (by omega) ?_ ?_⟩
    · rw [div_eq_mul_inv]
      exact t.1.trans_le (le_mul_of_one_le_right (v.trans t.1).le q.le)
    rw [div_eq_mul_inv]
    exact l

theorem por_debajo (h : Intervalo α β) (z : Ancho α β a r b s) (n : ℕ) :
    ∃i,n≤ i ∧ i<n+techo α β a r b s ∧ Dentro α β i := by
  classical
  have v : ∃i,n≤ i ∧ Dentro α β i := by
    obtain ⟨i,l,_,t⟩ := cubre h z n
    exact ⟨i,l,t⟩
  let i := Nat.find v
  have u : n≤ i ∧ Dentro α β i := Nat.find_spec v
  refine ⟨i,u.1,lt_of_not_ge fun g=>?_,u.2⟩
  obtain ⟨j,p,l,t⟩ := vuelve h z u.2 (by omega)
  exact Nat.find_min v (show i-j< i by omega) ⟨by omega,t⟩

theorem exacto (h : Intervalo α β) (z : Ancho α β a r b s) (B : ℕ) :
    (∀n,∃i,n≤ i ∧ i<n+B ∧ Dentro α β i) ↔ techo α β a r b s≤B := by
  refine ⟨necesario h z,fun l n=>?_⟩
  obtain ⟨i,p,q,t⟩ := por_debajo h z n
  exact ⟨i,p,by omega,t⟩

end CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque
#print axioms CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque.vuelve
#print axioms CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque.por_debajo
#print axioms CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque.exacto
