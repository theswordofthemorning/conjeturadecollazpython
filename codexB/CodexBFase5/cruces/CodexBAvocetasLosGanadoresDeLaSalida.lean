import CodexBAvocetasElTestExactoDeLasSalidas

/- Codex B · R1462 · Avocetas. Cada ganador que se encuentra en una salida inmediata obliga a un origen activo en el paso siguiente. -/
namespace CodexBAvocetasLosGanadoresDeLaSalida
open Salidas (T iterar sumar)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence precede)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasLaRelacionDeLasLlegadasNoMasTardias (Alcanza misma_clase positiva_x)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo)
open IgualdadIdentitaria (Collatz)
open CodexBAvocetasLaRespuestaFinalDeTodasLasCopias (Fondo)
open CodexBAvocetasElMinimoEnteroDeLasLlegadas (minimo visita_min acota)
open CodexBAvocetasElSiguienteDeUnaClase (siguiente)
open CodexBAvocetasElSumandoDeLaColumna (ultimo)
open CodexBAvocetasUnIntervaloDeTresMediosSinGanadores (fin Franja Copia cubre agota)
open CodexBAvocetasQuienEstrenaUnVertice (Nuevo prefijo unico inicio)
open CodexBAvocetasElMapaAntesDelCorte (mapa esta dentro crece)
open CodexBAvocetasLosEstrenosCuentanElCrecimiento (activos miembro reduce cantidad)
open CodexBAvocetasCerrarSinPedirSocioMenor (Completo sin_activos completo criterio franja)
open CodexBAvocetasLasDosPruebasConCualquierCierre (copia)
open CodexBAvocetasElUltimoFondoEnElIntervalo (Siempre caracter)
open CodexBAvocetasLaListaFinalDeLosEstrenos (finales finalista queda fija)
open CodexBAvocetasLaPendienteEnteraDeCadaMapa (pendiente inferior afin cero sin_fuga)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElPrimerOrigenAlCorte (Llega menor llega cota propio gana desciende limite)
open CodexBAvocetasCadaOrigenCubreUnIntervaloDeExtremos (tope cabe baja sucesor tramo acorta)
open CodexBAvocetasBastaElPrimerPasoQueSale (Sale todos pocos)

theorem mejor (q : n%2=1) (h : x<n) : T x<T n := by
  rw [T,T]
  split <;> split <;> omega

theorem retrocede (q : n%2=1) (h : Vence d (T n)) : Vence (d+1) n := by
  intro k l x e
  by_contra! b
  have g : iterar k x=iterar d (T n) := by rw [e,iterar]
  cases k with
  | zero =>
    have u : n≤T n := by rw [T];split <;> omega
    exact b.not_ge (u.trans (h 0 (Nat.zero_le _) x g))
  | succ k =>
    rw [iterar] at g
    exact (mejor q b).not_ge (h k (by omega) _ g)

theorem alta (p : 0<n) (q : n%2=1) (l : n≤L) (u : L<T n) (h : Vence d (T n)) :
    Nuevo L (d+1) n := by
  have v : tope d n=T n := (gana ..).mp h
  exact (tramo ..).mpr ⟨p,l,retrocede q h,u.trans_le v.ge⟩

theorem origen (s : Sale L y) (h : Vence d y) :
    ∃n,Nuevo L (d+1) n ∧ T n=y := by
  obtain ⟨n,p,l,q,rfl⟩ := CodexBAvocetasBastaElPrimerPasoQueSale.sale s
  exact ⟨n,alta p q l s.1 h,rfl⟩

theorem sigue (p : 0<n) (q : n%2=1) (l : n≤L) (u : L<T n) (h : Fondo (T n)) :
    Siempre L n := by
  intro d
  cases d with
  | zero => exact inicio p l
  | succ d => exact alta p q l u (h d)

end CodexBAvocetasLosGanadoresDeLaSalida
#print axioms CodexBAvocetasLosGanadoresDeLaSalida.mejor
#print axioms CodexBAvocetasLosGanadoresDeLaSalida.retrocede
#print axioms CodexBAvocetasLosGanadoresDeLaSalida.alta
#print axioms CodexBAvocetasLosGanadoresDeLaSalida.origen
#print axioms CodexBAvocetasLosGanadoresDeLaSalida.sigue
