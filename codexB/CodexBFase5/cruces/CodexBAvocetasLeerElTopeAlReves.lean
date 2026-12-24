import CodexBAvocetasLaFugaYElMayorCierre

/- Codex B · R1470 · Avocetas. El primer origen de toda llegada en plazo se calcula recorriendo las dos posibles preimágenes. Dos cotas permiten podar ese recorrido. -/
namespace CodexBAvocetasLeerElTopeAlReves
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza misma_clase positiva_x)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo)
open IgualdadIdentitaria (Collatz Identicos identicos_refl identicos_symm identicos_trans)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre agota)
open CodexBAvocetasLasCopiasPierdenEnLaPrimeraVuelta (Repite)
open CodexBAvocetasElTestDeUnaVueltaComun (si_pierden)
open CodexBAvocetasQuienEstrenaUnVertice (Nuevo prefijo inicio)
open CodexBAvocetasElMapaAntesDelCorte (mapa esta dentro)
open CodexBAvocetasLosEstrenosCuentanElCrecimiento (activos miembro reduce cantidad)
open CodexBAvocetasCerrarSinPedirSocioMenor (Completo sin_activos completo criterio franja)
open CodexBAvocetasLasDosPruebasConCualquierCierre (copia)
open CodexBAvocetasLaPendienteEnteraDeCadaMapa (pendiente inferior afin cero sin_fuga)
open CodexBAvocetasLaDiferenciaEntreDosIntervalos (mono)
open CodexBAvocetasElPrimerOrigenAlCorte (Llega menor llega cota propio gana desciende limite)
open CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos (tope cabe baja tramo)
open CodexBAvocetasBastaElPrimerPasoQueSale (Sale todos pocos)
open CodexBAvocetasLasPrimerasImagenesMaximas (maximo antes salida pleno)
open CodexBAvocetasElMayorExtremoQueCierra (futuro mayor logrado manda)
open CodexBAvocetasLosDosPredecesoresDeUnaVisita (retro inversa alcanza)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

theorem exacto (d n : ℕ) : menor d n=retro d (iterar d n) := by
  obtain ⟨k,t,e⟩ := alcanza d (iterar d n)
  obtain ⟨j,u,g⟩ := llega d n
  exact (cota ⟨k,t,e⟩).antisymm (CodexBAvocetasUnaPruebaRecursivaPorIndice.menor g u)

theorem corta (h : 3^d*(B+1)<2^d*(y+1)) : B<retro d y := by
  obtain ⟨k,t,e⟩ := alcanza d y
  by_contra! l
  have b := antes (x:=retro d y) t
  rw [e] at b
  exact h.not_ge (b.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right l 1)))

theorem multiplo (h : B<y) (t : y%3=0) (d : ℕ) : B<retro d y := by
  induction d generalizing y with
  | zero => rwa [CodexBAvocetasLosDosPredecesoresDeUnaVisita.cero]
  | succ d ih =>
    rw [CodexBAvocetasLosDosPredecesoresDeUnaVisita.paso,ite_eq_right (by omega),lt_min_iff,lt_min_iff]
    exact ⟨h,ih (by omega) (by omega),h⟩

end CodexBAvocetasLeerElTopeAlReves
#print axioms CodexBAvocetasLeerElTopeAlReves.exacto
#print axioms CodexBAvocetasLeerElTopeAlReves.corta
#print axioms CodexBAvocetasLeerElTopeAlReves.multiplo
