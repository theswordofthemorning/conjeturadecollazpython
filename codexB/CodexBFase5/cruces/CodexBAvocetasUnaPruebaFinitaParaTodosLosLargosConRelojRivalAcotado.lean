import CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta

/- Codex B · R1925 · Avocetas. Para saber si existe un adelanto de reloj a lo sumo H en cualquier guía basta mirar perfiles de largo menor que H. Toda respuesta afirmativa se reproduce con huecos acotados entre largos. -/
namespace CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado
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
open CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta (recurrente coloca)

open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (cerrada)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (fijo)

def Escapa (H : ℕ) := ∃L j,L+1≤H ∧ 8*j≤3*L ∧ Caso j L
def Real (H : ℕ) := ∃d n k,Ras d n ∧ k≤d ∧ k≤H ∧ Cita n d k

theorem repetida (h : Caso j L) :
    ∃B>0,∀m,∃d,m≤d ∧ d<m+B ∧ L+1<d ∧ ∀n,Ras d n → borde d<n →
      Realiza n d (L+1) := by
  obtain ⟨a,α,x,w,v⟩ := h
  obtain ⟨B,t,g⟩ := recurrente w
  refine ⟨B+1+L,by omega,fun m=>?_⟩
  obtain ⟨s,u,r,c,p,b⟩ := g m
  refine ⟨s+1+L,by omega,by omega,by omega,fun n z l=>?_⟩
  rw [fijo (cerrada l le_rfl n le_rfl) le_rfl (by omega) (Or.inl (CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos.firme z))]
  exact ⟨L+1,le_rfl,coloca z p u b (show Junta L x j from ⟨v.1,v.2.1⟩) (by omega)⟩

theorem limite : Real H → Escapa H := by
  rintro ⟨d,n,k,v,l,t,a⟩
  obtain ⟨L,j,u,_,b,h⟩ := primera v l ⟨k,le_rfl,a⟩
  exact ⟨L,j,u.trans t,b,h⟩

theorem real : Real H ↔ Escapa H := by
  refine ⟨limite,?_⟩
  rintro ⟨L,j,r,_,h⟩
  obtain ⟨B,_,t⟩ := repetida h
  obtain ⟨d,_,_,v,p⟩ := t 0
  obtain ⟨n,b,w⟩ := copia d (borde d)
  obtain ⟨k,l,c⟩ := p n w b
  exact ⟨d,n,k,w,by omega,by omega,c⟩

end CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado
#print axioms CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado.repetida
#print axioms CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado.limite
#print axioms CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado.real
