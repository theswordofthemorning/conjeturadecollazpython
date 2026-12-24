import CodexBAvocetasLaDiferenciaEntreDosIntervalos

/- Codex B · R1457 · Avocetas. El menor origen que llega no más tarde en un corte es no creciente en la fecha y termina en el mínimo de todas las llegadas. -/
namespace CodexBAvocetasElPrimerOrigenAlCorte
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

def Llega (d n x : ℕ) := ∃k≤d,iterar k x=iterar d n

theorem hay (d n : ℕ) : ∃x,Llega d n x := ⟨n,d,le_rfl,rfl⟩

open Classical in
noncomputable def menor (d n : ℕ) := Nat.find (hay d n)

theorem llega (d n : ℕ) : Llega d n (menor d n) := by
  classical
  exact Nat.find_spec (hay d n)

theorem cota (h : Llega d n x) : menor d n≤x := by
  classical
  exact Nat.find_min' (hay _ _) h

theorem propio (d n : ℕ) : menor d n≤n := cota ⟨_,le_rfl,rfl⟩

theorem gana (d n : ℕ) : Vence d n ↔ menor d n=n := by
  constructor
  · intro h
    obtain ⟨k,l,e⟩ := llega d n
    exact (propio d n).antisymm (h k l _ e)
  exact fun h k l x e=>h.ge.trans (cota ⟨k,l,e⟩)

theorem desciende (l : j≤d) : menor d n≤menor j n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨k,b,e⟩ := llega j n
  exact cota ⟨k+s,by omega,by rw [sumar,sumar j s,e]⟩

theorem limite (n : ℕ) : ∃D,∀d≥D,menor d n=minimo n := by
  obtain ⟨D,k,b,e⟩ := visita_min n
  refine ⟨D,fun d l=>?_⟩
  obtain ⟨i,c,g⟩ := llega d n
  exact ((desciende l).trans (cota ⟨k,b,e⟩)).antisymm (acota ⟨d,i,c,g⟩)

end CodexBAvocetasElPrimerOrigenAlCorte
#print axioms CodexBAvocetasElPrimerOrigenAlCorte.hay
#print axioms CodexBAvocetasElPrimerOrigenAlCorte.llega
#print axioms CodexBAvocetasElPrimerOrigenAlCorte.cota
#print axioms CodexBAvocetasElPrimerOrigenAlCorte.propio
#print axioms CodexBAvocetasElPrimerOrigenAlCorte.gana
#print axioms CodexBAvocetasElPrimerOrigenAlCorte.desciende
#print axioms CodexBAvocetasElPrimerOrigenAlCorte.limite
