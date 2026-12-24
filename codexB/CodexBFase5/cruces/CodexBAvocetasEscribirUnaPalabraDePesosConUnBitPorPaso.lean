import CodexBAvocetasUnaMatrizDeIgualdadesDecideTodosLosPresupuestos

/- Codex B · R1958 · Avocetas. Se construye el origen en el bloque binario inicial sin enumerar las clases. En cada paso se corrige, si hace falta, un solo bit nuevo. -/
namespace CodexBAvocetasEscribirUnaPalabraDePesosConUnBitPorPaso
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

def extiende_bit (i x b : ℕ) := if iterar i x%2=b then x else x+2^i

def escribe (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => extiende_bit i (escribe f i) (f (i+1)-f i)

theorem conserva (v : k≤ i) : peso k (extiende_bit i x b)=peso k x := by
  have a : extiende_bit i x b≡x [MOD 2^i] := by
    rw [extiende_bit];split <;> simp [Nat.ModEq]
  exact decide_pesos.mp a k v

theorem corrige (i x : ℕ) (p : b≤1) : iterar i (extiende_bit i x b)%2=b := by
  rw [extiende_bit]
  split
  · assumption
  have e := (alzar i x 1).1
  rw [mul_one,mul_one] at e
  rw [e]
  have z := impar (peso i x)
  omega

theorem construye {f : ℕ → ℕ} (h : Posible f L) :
    escribe f L<2^L ∧ ∀i≤L,peso i (escribe f L)=f i := by
  induction L with
  | zero =>
    refine ⟨by simp [escribe],fun i u=>?_⟩
    rw [show i=0 by omega,peso,h.1]
  | succ L ih =>
    obtain ⟨t,v⟩ := ih ⟨h.1,fun _ l=>h.2 _ (by omega)⟩
    obtain ⟨a,p⟩ := h.2 L (by omega)
    rw [escribe]
    constructor
    · rw [extiende_bit,pow_succ];split <;> omega
    intro i l
    rcases le_or_gt i L with b|b
    · rw [conserva b,v i b]
    rw [show i=L+1 by omega,partes,corrige _ _ (by omega),conserva le_rfl,v L le_rfl]
    omega

end CodexBAvocetasEscribirUnaPalabraDePesosConUnBitPorPaso
#print axioms CodexBAvocetasEscribirUnaPalabraDePesosConUnBitPorPaso.conserva
#print axioms CodexBAvocetasEscribirUnaPalabraDePesosConUnBitPorPaso.corrige
#print axioms CodexBAvocetasEscribirUnaPalabraDePesosConUnBitPorPaso.construye
