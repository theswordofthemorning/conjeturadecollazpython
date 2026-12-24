import CodexBAvocetasSinAcotarElLargoDeLaGuia

/- Codex B · R1924 · Avocetas. Cada tramo de la franja se realiza después de una pausa en la guía de peso mínimo, con separación acotada entre las fechas posibles. -/
namespace CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (SinAtajo ConAtajo alternativas)
open CodexBAvocetasTodaLaGuiaOUnSoloAtajo (libre toda_copia)
open CodexBAvocetasUnSoloCertificadoImpideTodosLosAdelantosHastaUnRecord (congela)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (dobla paridad avance ultimo tramo valor cero uno siguiente orden)
open CodexBAvocetasSiNingunSufijoPesaMasGanaElRelojCompleto (Supera separar obliga a_tiempo)
open CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor (BajoTres otra gana recorta esencial)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa bit)
open CodexBAvocetasElRitmoDeLasSegundasClases (no_juntas)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa fase_mayor)
open CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno (peso_temprano)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj)
open CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias (al_menos)
open CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj (igualdad)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (distancia)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla suficiente)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma)
open CodexBAvocetasLaGuiaNoNecesitaUnBordeParaExcluirAlRival (copia sin_reunion total sin_tope)
open CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa (cuenta resto respira inversas franja)
open CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar (primero menores cola conserva restante)
open CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia (recorta_reloj extrae visita primera)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas barrera guia sin_busca sin_cita comun)

variable {α : ℚ}
open CodexBAvocetasUnIntervaloDeFasesConDosRazonesDeRetorno (Intervalo)
open CodexBAvocetasUnPlazoFijoParaCualquierPosicionInicial (frecuente)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (quedan)

theorem recurrente (h : Franja α L n) :
    ∃B>0,∀m,∃s,0<s ∧ m≤s ∧ s<m+B ∧ Activa (s+1) ∧ Franja (1/fase (s+1)) L n := by
  obtain ⟨β,t,z,w⟩ := quedan h
  have p : 0<α := by linarith [h.1]
  have q : 0<β := p.trans t
  have r : 2/3<1/β := by
    rw [div_lt_div_iff₀ (by norm_num) q]
    linarith
  have a : Intervalo (1/β) (1/α) := by
    refine ⟨by linarith,one_div_lt_one_div_of_lt p t,?_⟩
    rw [div_le_iff₀ p,one_mul]
    exact h.1
  obtain ⟨B,_,g⟩ := frecuente a
  refine ⟨B+1,by omega,fun m=>?_⟩
  obtain ⟨d,b,c,u,v⟩ := g (m+2)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  have f : 0<fase (s+1) := positiva ..
  refine ⟨s,by omega,by omega,by omega,(fase_mayor _).mpr (r.trans u).le,w _ ?_ ?_⟩
  · rw [le_div_iff₀ f,mul_comm]
    rwa [le_div_iff₀ p] at v
  rw [div_le_iff₀ f,mul_comm]
  rw [div_lt_iff₀ q] at u
  exact u.le

theorem coloca (v : Ras (s+1+L) n) (p : Activa (s+1)) (t : 0<s)
    (h : Franja (1/fase (s+1)) L x) (a : Junta L x j) (b : j%3=1) :
    Mejor n (s+1+L) (L+1) := by
  have w := franja t v p
  have z := (misma h w le_rfl).mp a
  have r := resto (corta v (by omega)) t p
  obtain ⟨y,c,e⟩ := CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva.entra (show (iterar (s+1) n+j)%3=2 by omega)
  refine ⟨y,by rw [iterar,e,←z.1,←sumar],Or.inl ?_⟩
  have u : peso (L+1) y=peso L (iterar (s+1) n)+1 := by rw [peso,e,←z.2,c];omega
  have g : 3^peso (s+1) n<3*2^s := by
    rw [v _ (by omega : s+1≤s+1+L),(reloj t).mp p]
    exact estricto _
  rw [u,suma,pow_add 3,pow_add 2 (s+1) L]
  calc
    _ < 2^(L+1)*(3*2^s*3^peso L (iterar (s+1) n)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right g (by positivity)) (by positivity)
    _ = _ := by rw [pow_succ 2 L,pow_succ 2 s,pow_succ 3];ring

end CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta
#print axioms CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta.recurrente
#print axioms CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta.coloca
