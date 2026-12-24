import CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar

/- Codex B · R1922 · Avocetas. Un encuentro real de una guía en fecha d obliga a una reunión de igual peso y distancia cuatro módulo seis con menos pasos que el rival si éste no tarda más que d. -/
namespace CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia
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
open CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa (cuenta resto respira inversas franja)
open CodexBAvocetasTodoPrimerAdelantoSeRecortaDespuesDelPasoImpar (primero menores cola conserva restante)

theorem recorta_reloj (h : Ras (s+1+L) n) (m : Inicial n (s+1+L) (L+1) x) (t : 0<s) :
    ∃j,8*j≤3*L ∧ Caso j L := by
  have p := (cuenta m t).1
  have a := resto (corta h (by omega)) t p
  have w := franja t h p
  have e := restante h m t
  obtain ⟨j,l,u,b⟩ := distancia w e a (primero m).2
  exact ⟨j,b,u,_,_,w,l ▸ e⟩

theorem extrae (h : Ras d n) (m : Inicial n d k x) (l : k≤d) :
    ∃L j,k=L+1 ∧ k+2≤d ∧ 8*j≤3*L ∧ Caso j L := by
  rcases l.eq_or_lt with rfl|v
  · exact (igualdad h m).elim
  obtain ⟨a,b⟩ := al_menos h m v
  obtain ⟨L,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  let s := d-(L+1)
  have r : d=s+1+L := by unfold s;omega
  rw [r] at h m
  obtain ⟨j,p,q⟩ := recorta_reloj h m (by unfold s;omega)
  exact ⟨L,j,rfl,b,p,q⟩

theorem visita (h : Ras d n) (l : K≤d) (t : Busca n d K) :
    ∃L j,L+1≤K ∧ L+3≤d ∧ 8*j≤3*L ∧ Caso j L := by
  obtain ⟨k,u,x,m⟩ := existe_inicial t
  obtain ⟨L,j,rfl,b,z⟩ := extrae h m (u.trans l)
  exact ⟨L,j,u,b,z⟩

theorem primera (h : Ras d n) (l : K≤d) (t : Realiza n d K) :
    ∃L j,L+1≤K ∧ L+3≤d ∧ 8*j≤3*L ∧ Caso j L :=
  visita h l (recorta (esencial h) l t)

end CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia
#print axioms CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia.recorta_reloj
#print axioms CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia.extrae
#print axioms CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia.visita
#print axioms CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia.primera
