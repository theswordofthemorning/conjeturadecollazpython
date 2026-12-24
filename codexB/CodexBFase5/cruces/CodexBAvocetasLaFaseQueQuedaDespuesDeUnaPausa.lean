import CodexBAvocetasLaGuiaNoNecesitaUnBordeParaExcluirAlRival

/- Codex B · R1920 · Avocetas. Si el rival usa L+1 pasos, la visita de la guía que inicia el tramo de L pasos tiene resto uno módulo tres y pertenece a la franja. -/
namespace CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa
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
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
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

theorem cuenta (m : Inicial n (s+1+L) (L+1) x) (t : 0<s) :
    Activa (s+1) ∧ minimo s+peso (L+1) x=peso (s+1+L) n+1 := by
  have h := peso_temprano m (by omega) (by omega)
  rwa [show s+1+L-(L+1)=s by omega] at h

theorem resto (h : Ras (s+1) n) (t : 0<s) (p : Activa (s+1)) :
    iterar (s+1) n%3=1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  have a := (reloj t).mp p
  have r := (bit h).mpr a
  have v : iterar j n%2≠0 := fun z=>no_juntas
    ((bit (corta h (by omega : j+1≤j+1+1))).mp z) a
  have b (i : ℕ) : iterar (i+1) n=T (iterar i n) := by rw [sumar,iterar,iterar]
  rw [b,T,ite_eq_left r,b,T,ite_eq_right v]
  rw [b,T,ite_eq_right v] at r
  omega

theorem respira (t : 0<s) (a : Activa (s+1)) :
    1≤1/fase (s+1) ∧ 1/fase (s+1)<3/2 := by
  have p := (reloj t).mp a
  have v : fase (s+1)=2*fase s := by
    rw [fase,p,fase,factor,factor,pow_succ]
    ring
  have u : 2/3<fase (s+1) := by linarith only [v,(rango s).1]
  rw [one_le_div (by linarith),div_lt_div_iff₀ (by linarith) (by norm_num)]
  exact ⟨(rango _).2,by linarith⟩

theorem inversas (h : Ras (e+L) n) (l : i≤L) :
    fase e*inversa i (iterar e n)=fase (e+i) := by
  change factor e (minimo e)*factor i (peso i (iterar e n))=factor (e+i) (minimo (e+i))
  rw [←CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.suma,
    ←h _ (by omega : e≤e+L),←suma,h _ (by omega)]

theorem franja (t : 0<s) (h : Ras (s+1+L) n) (a : Activa (s+1)) :
    Franja (1/fase (s+1)) L (iterar (s+1) n) := by
  obtain ⟨p,q⟩ := respira t a
  refine ⟨p,q,fun i l=>?_⟩
  have u : 0<fase (s+1) := positiva ..
  have e := inversas h l
  have b := rango (s+1+i)
  rw [le_div_iff₀ u,div_lt_iff₀ u]
  constructor <;> linarith only [e,b.1,b.2]

end CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa
#print axioms CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa.cuenta
#print axioms CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa.resto
#print axioms CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa.respira
#print axioms CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa.inversas
#print axioms CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa.franja
