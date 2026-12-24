import CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases

/- Codex B · R1956 · Avocetas. Una reunión con igual peso e igual reloj a distancia uno módulo tres en cualquier fila admisible es suficiente. Para decidir la existencia basta comprobar distancias cuatro módulo seis hasta tres octavos del largo. -/
namespace CodexBAvocetasAritmeticaDeUnSoloRelojEnLaTrayectoriaDoble
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen (orden)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (entra)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo perfil Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (preparados retrocede)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta firme)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja)
open CodexBAvocetasDosPasosFijanElRestoDeLaGuia (recorte)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela iguala_pesos)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (cuando)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (representada)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta (prolonga)
open CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes (fuerza)
open CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna (Dos)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta (peso_del_corte fase_del_corte ancla)
open CodexBAvocetasUnaDistanciaProduceUnEncuentroEnElUltimoPasoDelRival (mismo_perfil coloca encuentro)
open CodexBAvocetasUnaSolaColumnaUnRelojExactoYUnOrigenLibreDeEleccion (fin ultimo muestra equivalente)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (desde)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (extiende reduce)
open CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura (arbitraria)
open CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases (Centro existe fila lado lee)

def hallazgo (M u : ℕ) := ∃i≤M,Activa (i+1) ∧
  ∃j,j%6=4 ∧ 8*j≤3*M ∧ Junta M (fila M i u) j

theorem sirve (w : Franja (escala i) M x) (b : i≤M)
    (a : Activa (i+1)) (h : Junta M x j) (t : j%3=1) : Escapa (M+1) := by
  obtain ⟨n,g,v⟩ := arbitraria M (M+2) (borde (M+1))
  have p := retrocede v.2 (show i+2≤M+2 by omega)
  have r : i+(M-i)+1=M+1 := by omega
  have c := encuentro a p (corta v.1 (Nat.sub_le M i)) w (by omega) h t (by rw [r];exact g)
  rw [r] at c
  exact fuerza v.1 v.2 g ⟨M-i,by omega,M+1,le_rfl,c⟩

theorem necesario (h : Centro M u) (v : Escapa (M+1)) : hallazgo M u := by
  obtain ⟨L,j,l,b,a,α,x,w,z⟩ := v
  obtain ⟨i,p,r,t⟩ := lee h w (by omega) (show Junta L x j from ⟨z.1,z.2.1⟩)
  exact ⟨i,by omega,r,j,a,by omega,t⟩

theorem suficiente (h : Centro M u) (v : hallazgo M u) : Escapa (M+1) := by
  obtain ⟨i,b,a,j,t,_,z⟩ := v
  exact sirve (lado h b a) b a z (by omega)

end CodexBAvocetasAritmeticaDeUnSoloRelojEnLaTrayectoriaDoble
#print axioms CodexBAvocetasAritmeticaDeUnSoloRelojEnLaTrayectoriaDoble.sirve
#print axioms CodexBAvocetasAritmeticaDeUnSoloRelojEnLaTrayectoriaDoble.necesario
#print axioms CodexBAvocetasAritmeticaDeUnSoloRelojEnLaTrayectoriaDoble.suficiente
