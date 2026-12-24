import CodexBAvocetasElPlazoDeLaListaDeFirmas

/- Codex B · R1187 · Avocetas. El tablero completo a una altura equivale a pedir sólo las reuniones en las salidas de firmas nuevas que resisten, de esa altura y de las anteriores. -/
namespace CodexBAvocetasLaListaExactaDeSalidas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasUnBordeNoTieneVecina (recorta)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (positivo)
open CodexBAvocetasLaAlturaDeUnSoloRepresentante (Origen desde)
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel)
open CodexBAvocetasTresMarcasArrastranLaCuarta (Prueba Crece Tres)
open CodexBAvocetasSeDuplicaLaFranja (Tramo)
open CodexBAvocetasLaInduccionPorAlturas (Pares dobla)
open CodexBAvocetasOchentaPasosParaLaBase (Final creciente pares inicial a_uno contacto sigue)
open CodexBAvocetasCadaRamaAltaTieneCompania (Una avanza cambia)
open CodexBAvocetasUnSoloRepartoEnLaMismaAltura (cita)
open CodexBAvocetasUnaParejaEnLugarDeDos (Superior reloj arriba)
open CodexBAvocetasTransportarLosCuatroRelojes (traslada)
open CodexBAvocetasTrasladarLaParejaAlta (Alta columna mueve ligera baja)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasDecision (tablero)
open IgualdadIdentitaria (Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste orden techo pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno positiva testigo anteriores)
open CodexBAvocetasReunionOEntradaEnElCiclo (Alternativa delante despues duplica)
open CodexBAvocetasUnaSolaBajadaLiberaLaFirma (salida alternativa)
open CodexBAvocetasElPlazoDeLaListaDeFirmas (total superior camino)

def Piso (d q : ℕ) := ∀w y, Dificil d w y → Salida w y q

theorem al_corte (f : Firma d i w y) (l : Alta d i q) : Salida w y q := by
  exact traslada (m:=d) (n:=0) (by rw [iterar,baja f 2]) (by rw [iterar,baja f 3]) l

theorem necesaria (h : Nivel (Una q) (2^d)) : Lista d q := by
  intro m l w y g
  obtain ⟨i,f,_,_,_⟩ := testigo g
  have v := positiva f g.1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have a := CodexBAvocetasCincoNivelesDeMargen.eleva f k
  exact al_corte a ((columna ..).mp (h _ (Nat.mul_pos (by positivity) v) a.bajo))

theorem criterio (d : ℕ) : (∃q, tablero 0 1 0 d q=true) ↔ ∃q, Lista d q := by
  rw [arriba,reloj]
  constructor
  · rintro ⟨q,f⟩
    exact ⟨q,necesaria f⟩
  rintro ⟨q,f⟩
  exact ⟨_,superior f⟩

theorem agrega (h : Lista d q) (g : Piso (d+1) r) : Lista (d+1) (max q r) := by
  intro m u w y v
  rcases Nat.eq_or_lt_of_le u with rfl|l
  · exact amplia (g w y v) (le_max_right ..)
  exact amplia (h m (by omega) w y v) (le_max_left ..)

theorem escalon (d : ℕ) :
    (∃q, tablero 0 1 0 (d+1) q=true) ↔
      (∃q, tablero 0 1 0 d q=true) ∧ ∃q, Piso (d+1) q := by
  rw [criterio,criterio]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨⟨q,anteriores h (by omega)⟩,q,h _ le_rfl⟩
  rintro ⟨⟨q,h⟩,r,g⟩
  exact ⟨_,agrega h g⟩

theorem global : Collatz ↔ ∀H, ∃d≥H, ∃q, Lista d q := by
  simp only [←criterio]
  exact CodexBAvocetasCobertura.criterio (by decide) 0 0

end CodexBAvocetasLaListaExactaDeSalidas
#print axioms CodexBAvocetasLaListaExactaDeSalidas.al_corte
#print axioms CodexBAvocetasLaListaExactaDeSalidas.necesaria
#print axioms CodexBAvocetasLaListaExactaDeSalidas.criterio
#print axioms CodexBAvocetasLaListaExactaDeSalidas.agrega
#print axioms CodexBAvocetasLaListaExactaDeSalidas.escalon
#print axioms CodexBAvocetasLaListaExactaDeSalidas.global
