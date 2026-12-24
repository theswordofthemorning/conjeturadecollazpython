import CodexBAvocetasLosDosExtremosSinFuga

/- Codex B · R1483 · Avocetas. Para concluir Collatz basta y hace falta que el primer mapa abierto crezca sin límite y siga coincidiendo con el primer ganador en plazos sin cota. -/
namespace CodexBAvocetasLaAlternativaDeLosDosPrimeros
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
open CodexBAvocetasLeerElTopeAlReves (exacto corta multiplo)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo positivo anterior previa aislado)
open CodexBAvocetasSiLosAnterioresYaTienenSocio (Resuelto dos cubierto acorta sincroniza)
open CodexBAvocetasElPrimerGanadorMayorQueUno (primero previo solo hasta sube)
open CodexBAvocetasElPrimerGanadorYElPrimerFallo (base)
open CodexBAvocetasElPrimerMapaQueNoCierra (abierto falta orden)
open CodexBAvocetasLaRepeticionQueSeparaLosDosIndices (separa existe detecta exacta)
open CodexBAvocetasSiSeSeparanElFalloEsDefinitivo (firme ciclo conserva)
open CodexBAvocetasLaSeparacionReconoceElPrimerCiclo (MenorFallo caracteriza)

theorem global :
    Collatz ↔ (∀n,0<n → ¬Libre n) ∧ ∀D,∃d≥D,primero d=abierto d := by
  constructor
  · intro h
    apply And.intro
    · apply CodexBAvocetasLosDosExtremosSinFuga.ilimitado.mpr
      intro M
      obtain ⟨D,v⟩ := CodexBAvocetasElPrimerGanadorYElPrimerFallo.global.mp h M
      exact ⟨D+1,fun d l=>(v d (by omega)).trans_le (orden (by omega : 0<d)).1⟩
    exact fun D=>⟨D+1,Nat.le_succ _,CodexBAvocetasLaSeparacionReconoceElPrimerCiclo.iguales h (Nat.succ_pos D)⟩
  rintro ⟨h,t⟩ n p
  obtain ⟨D,b⟩ := CodexBAvocetasLosDosExtremosSinFuga.ilimitado.mp h n
  obtain ⟨d,l,e⟩ := t D
  exact CodexBAvocetasElPrimerGanadorYElPrimerFallo.anterior d n p (by rw [e];exact b d l)

theorem mas_fuerte :
    Collatz ↔ (∀n,0<n → ¬Libre n) ∧ ∀d>0,primero d=abierto d := by
  constructor
  · intro h
    exact ⟨(global.mp h).1,fun _ p=>CodexBAvocetasLaSeparacionReconoceElPrimerCiclo.iguales h p⟩
  exact fun ⟨h,t⟩=>global.mpr ⟨h,fun D=>⟨D+1,Nat.le_succ D,t _ (by omega)⟩⟩

end CodexBAvocetasLaAlternativaDeLosDosPrimeros
#print axioms CodexBAvocetasLaAlternativaDeLosDosPrimeros.global
#print axioms CodexBAvocetasLaAlternativaDeLosDosPrimeros.mas_fuerte
