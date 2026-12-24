import CodexBAvocetasEscribirUnaPalabraDePesosConUnBitPorPaso

/- Codex B · R1959 · Avocetas. Una sola suma de dos pesos prescritos determina el origen de la trayectoria doble en el bloque de dos veces M bits. -/
namespace CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble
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
open CodexBAvocetasAritmeticaDeUnSoloRelojEnLaTrayectoriaDoble (hallazgo sirve necesario suficiente)
open CodexBAvocetasUnaMatrizDeIgualdadesDecideTodosLosPresupuestos (prueba sin_filtro recorta)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (decide_pesos mismo_resto Posible)
open CodexBAvocetasEscribirUnaPalabraDePesosConUnBitPorPaso (extiende_bit escribe conserva corrige construye)

def objetivo (M i : ℕ) := perfil M i+minimo (i-M)
def origen (M : ℕ) := escribe (objetivo M) (M+M)

theorem pesos : Centro M u ↔ ∀i≤M+M,peso i u=objetivo M i := by
  have z : minimo 0=0 := by decide +kernel
  have r : inferior 0=0 := by decide +kernel
  constructor
  · intro h i l
    rcases le_total i M with b|b
    · rw [h.1 i b,objetivo,Nat.sub_eq_zero_of_le b,z,add_zero]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b
    rw [suma,iguala_pesos h.1,h.2 _ (by omega),objetivo,perfil,Nat.sub_eq_zero_of_le (by omega : M≤M+k),r,
      Nat.sub_zero,Nat.add_sub_cancel_left]
  intro p
  have a : ∀i≤M,peso i u=perfil M i := by
    intro i t
    rw [p i (by omega),objetivo,Nat.sub_eq_zero_of_le t,z,add_zero]
  refine ⟨a,fun i t=>?_⟩
  have e := p (M+i) (by omega)
  rw [suma,iguala_pesos a,objetivo,perfil,Nat.sub_eq_zero_of_le (by omega : M≤M+i),r,
    Nat.sub_zero,Nat.add_sub_cancel_left] at e
  omega

theorem posible (M : ℕ) : Posible (objetivo M) (M+M) := by
  obtain ⟨u,_,v⟩ := existe M
  have p := pesos.mp v
  refine ⟨by rw [←p 0 (by omega),peso],fun i t=>?_⟩
  rw [←p i t.le,←p (i+1) t,partes]
  omega

theorem centro (M : ℕ) : origen M<2^(M+M) ∧ Centro M (origen M) :=
  ⟨(construye (posible M)).1,pesos.mpr (construye (posible M)).2⟩

theorem unica (v : Centro M u) (t : u<2^(M+M)) : u=origen M := by
  have a := centro M
  have e : u%2^(M+M)=origen M%2^(M+M) :=
    mismo_resto fun i l=>(pesos.mp v i l).trans (pesos.mp a.2 i l).symm
  rwa [Nat.mod_eq_of_lt t,Nat.mod_eq_of_lt a.1] at e

end CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble
#print axioms CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble.pesos
#print axioms CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble.posible
#print axioms CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble.centro
#print axioms CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble.unica
