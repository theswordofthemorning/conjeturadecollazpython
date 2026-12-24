import CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno

/- Codex B · R1858 · Avocetas. Si hay acuerdo en el rectángulo, cada esquina fuera de los ejes usa el mismo calendario, según la diferencia o la diferencia más uno. -/
namespace CodexBAvocetasUnSoloCalendarioParaLasDosFechasDeUnaEsquina
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas misma)
open CodexBAvocetasElEncuentroQueInvierteLasDosPendientes (Vuelco orden siempre)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (Seguro real)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero alta)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial razon)
open CodexBAvocetasSoloCuentanLosTritosDelRetraso (tritos acota mon exceso)
open CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion (arriba abajo)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (paso trozo)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza primera alcanza fijo)
open CodexBAvocetasCuandoDesaparecenTodosLosTritos (sube_previa)
open CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios (cabe tres)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango)
open CodexBAvocetasUnaSolaNormalizacionEnCadaFecha (unica llega)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (estricto distinta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa activa iguala inferior fase_mayor compatible)
open CodexBAvocetasSiElRivalLlegaDespuesLaDiferenciaEstaActiva (tarde peso_tarde)
open CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno (temprano peso_temprano)

open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo)

theorem inicial (h : Acuerdo D K n) (u : d≤D) (v : k≤K)
    (e : Esquina n d k) : ∃x,Inicial n d k x := by
  obtain ⟨i,a,j,b,t⟩ := (h d u k v).mp ⟨d,le_rfl,k,le_rfl,e.1⟩
  have p := CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde.minima.mp e
  have r := p.2 i a j b ((h i (a.trans u) j (b.trans v)).mpr
    ⟨i,le_rfl,j,le_rfl,t⟩)
  rw [r.1,r.2] at t
  obtain ⟨x,l⟩ := t
  refine ⟨x,l,fun j z w=>?_⟩
  exact z.ne (p.2 d le_rfl j z.le ((h d u j (z.le.trans v)).mpr
    ⟨d,le_rfl,j,le_rfl,w⟩)).2

theorem primera_esquina (a : ¬Vuelco H n) (u : d≤H) (v : k≤H)
    (e : Esquina n d k) (l : x<n) (t : iterar k x=iterar d n) : Inicial n d k x := by
  have b : Primero n (iterar d n) k x := by
    refine ⟨l,t,fun j r y z c=>?_⟩
    exact r.ne (e.2 d le_rfl j r.le ⟨y,z,c⟩).2
  obtain ⟨_,_,h⟩ := inicial (CodexBAvocetasLocalizarUnVuelcoCuandoFallaElAcuerdo.evita a) u v e
  exact ⟨primera a u v b,h⟩

theorem despues (h : Acuerdo D K n) (u : d≤D) (v : k≤K)
    (e : Esquina n d k) (l : d≤k) : Activa (k-d) := by
  obtain ⟨_,m⟩ := inicial h u v e
  exact (fase_mayor _).mpr (peso_tarde m l).1

theorem antes (h : Acuerdo D K n) (u : d≤D) (v : k≤K)
    (e : Esquina n d k) (p : 0<k) (l : k<d) : Activa (d-k+1) := by
  obtain ⟨_,m⟩ := inicial h u v e
  exact (peso_temprano m p l).1

end CodexBAvocetasUnSoloCalendarioParaLasDosFechasDeUnaEsquina
#print axioms CodexBAvocetasUnSoloCalendarioParaLasDosFechasDeUnaEsquina.inicial
#print axioms CodexBAvocetasUnSoloCalendarioParaLasDosFechasDeUnaEsquina.primera_esquina
#print axioms CodexBAvocetasUnSoloCalendarioParaLasDosFechasDeUnaEsquina.despues
#print axioms CodexBAvocetasUnSoloCalendarioParaLasDosFechasDeUnaEsquina.antes
