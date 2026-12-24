import CodexBAvocetasUnaPreguntaPorRecord

/- Codex B · R1376 · Avocetas. Un primer natural sin llegada al uno forzaría la pregunta de ramas bajas de su propio récord. -/
namespace CodexBAvocetasElPrimerHuecoTieneQueSerUnRecord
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

theorem cabe (g : Brecha d) (h : Intervalo (2^d)) (r : Unica d) :
    Intervalo (2^(d+1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p l
    by_cases a : n<2^d
    · exact h _ p a
    by_cases e : n=1
    · exact (llega_a_1_iff n).mpr (by rw [e];exact identicos_refl 1)
    by_contra t
    have m : ∀x<n, 0<x → LlegaA1 x := fun x b q=>ih x b q (b.trans l)
    have b := CodexBAvocetasCuandoElRecordBastaParaElIntervalo.necesaria p t m d
    rw [pow_succ] at l
    have q : 0<d := by
      by_contra! u
      rw [show d=0 by omega,pow_zero] at l
      omega
    let i := n-2^d
    have c : i<2^d := by unfold i;omega
    have u : n=i+2^d := by unfold i;omega
    have j : Vence d (i+2^d*1) := by rw [mul_one,←u];exact b
    have z := (todas_iguales g c (by decide : 0<1)).mp j
    have f : Firma d i (peso d i) (iterar d i) := ⟨c,rfl,rfl⟩
    have v := (pregunta f).mp (r _ _ (peso_positivo c q z) ((principal f).mp z.1))
    rw [←u] at v
    exact t (transfiere v (h _ (CodexBAvocetasElExtremoSiemprePerteneceAlArbol.no_cero z q) c))

theorem escalon (g : Brecha d) :
    Intervalo (2^(d+1)) ↔ Intervalo (2^d) ∧ Unica d :=
  ⟨fun h=>⟨CodexBAvocetasCollatzSoloConLasFilasDeLosRecords.previa h
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),exige h⟩,fun h=>cabe g h.1 h.2⟩

end CodexBAvocetasElPrimerHuecoTieneQueSerUnRecord
#print axioms CodexBAvocetasElPrimerHuecoTieneQueSerUnRecord.cabe
#print axioms CodexBAvocetasElPrimerHuecoTieneQueSerUnRecord.escalon
