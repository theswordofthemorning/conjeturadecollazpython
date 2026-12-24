import CodexBAvocetasElPrimerHuecoTieneQueSerUnRecord

/- Codex B · R1377 · Avocetas. Equivalencia hasta dos elevado a 128 sin hipótesis externas y equivalencia global suponiendo la cota de Rhin. -/
namespace CodexBAvocetasLasDosRamasBajasDeCadaRecord
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLosDosCocientesDeUnaVisita (sube corta)
open CodexBAvocetasLosCocientesDeLasCuatroRamas (partes)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (pico nivel alcanza)
open CodexBAvocetasElResponsableTambienEsPregunta (Record)
open CodexBAvocetasGanarPorLaPendiente (Domina gana producto)
open CodexBAvocetasElMismoRecordEnTodasLasCopias (principal)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida Menor abajo test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda arbol caracteriza)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence todas no_baja copia_menor)
open CodexBAvocetasElErrorDeUnaEntradaSinSocioMenor (acota)
open CodexBAvocetasElSaltoEnteroEntreDosPendientes (igual_salida)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo transfiere pareja copia visita)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaDistanciaEntreDosPotencias (Brecha finita)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin entera)
open CodexBAvocetasDelLogaritmoALaBrecha (brecha)
open CodexBAvocetasElPesoAbsorbidoPorLaDiferencia (salto)
open CodexBAvocetasUnaSolaCopiaAltaBasta (todas_iguales)
open CodexBAvocetasUnaPreguntaPorRecord (Unica pregunta exige peso_positivo)
open CodexBAvocetasElPrimerHuecoTieneQueSerUnRecord (escalon)

theorem prefijo (g : Brecha d) :
    Intervalo (2^(d+1)) ↔ ∀m≤d,Unica m := by
  induction d with
  | zero =>
    rw [escalon g,pow_zero]
    exact ⟨fun a m l=>by rw [show m=0 by omega];exact a.2,
      fun a=>⟨fun n p t=>by omega,a 0 le_rfl⟩⟩
  | succ d ih =>
    have h : Brecha d := fun m l=>g m (by omega)
    rw [escalon g,ih h]
    refine ⟨fun a m l=>?_,fun a=>⟨fun m l=>a m (by omega),a _ le_rfl⟩⟩
    rcases eq_or_lt_of_le l with e|e
    · rw [e];exact a.2
    exact a.1 m (by omega)

theorem tramo :
    Intervalo (2^128) ↔ ∀m≤127,Unica m := prefijo finita

theorem global (h : ∀d,Brecha d) :
    Collatz ↔ ∀d,Unica d := by
  constructor
  · exact fun v d=>exige (fun n p _=>v n p)
  intro v n p
  have l : n<2^(n+1) := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  exact (prefijo (h n)).mpr (fun m _=>v m) n p l

theorem con_rhin (h : Rhin) : Collatz ↔ ∀d,Unica d :=
  global (brecha h)

end CodexBAvocetasLasDosRamasBajasDeCadaRecord
#print axioms CodexBAvocetasLasDosRamasBajasDeCadaRecord.prefijo
#print axioms CodexBAvocetasLasDosRamasBajasDeCadaRecord.tramo
#print axioms CodexBAvocetasLasDosRamasBajasDeCadaRecord.global
#print axioms CodexBAvocetasLasDosRamasBajasDeCadaRecord.con_rhin
