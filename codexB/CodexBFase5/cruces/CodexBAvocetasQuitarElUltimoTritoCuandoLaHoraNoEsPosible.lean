import CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos

/- Codex B · R1861 · Avocetas. El período común se ajusta a la última fecha activa sin perder ninguna esquina ni la prueba en fechas fijas. -/
namespace CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible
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
open CodexBAvocetasUnSoloCalendarioParaLasDosFechasDeUnaEsquina (inicial primera_esquina despues antes)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa)
open CodexBAvocetasElRitmoDeLasSegundasClases (uno no_juntas aparece retorno)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj salta unica_direccion cambia nunca)
open CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos (ultima cupo activa_ultima le_ultima mayor_ultima cerca exacta cuenta)

open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (fecha)
open CodexBAvocetasCuandoDesaparecenTodosLosTritos (copia_real)

def vuelta (D g : ℕ) := 2^D*3^cupo g

theorem corta (n d g : ℕ) : Busca n d (d+g) ↔ Busca n d (d+ultima g) := by
  constructor
  · intro h
    obtain ⟨k,u,x,m⟩ := existe_inicial h
    exact ⟨k,(cuenta m u).1,x,m.1⟩
  rintro ⟨k,l,t⟩
  exact ⟨k,l.trans (Nat.add_le_add_left (le_ultima g) d),t⟩

theorem misma_fecha (a : d≤D) (l : K≤d+g) (q : ℕ) :
    Busca (n+vuelta D g*q) d K ↔ Busca n d K := by
  rw [vuelta,cupo,iguala (activa_ultima g),←paso]
  obtain ⟨t,v,e⟩ := trozo (g:=ultima g) a q
  rw [v]
  constructor
  · intro h
    obtain ⟨k,b,x,m⟩ := existe_inicial h
    exact ⟨k,b,abajo m.1 (exceso m (cuenta m (b.trans l)).1) e⟩
  intro h
  obtain ⟨k,b,x,m⟩ := existe_inicial h
  exact ⟨k,b,arriba m.1 (exceso m (cuenta m (b.trans l)).1) e⟩

theorem todo (a : d≤D) (l : k≤K) (q : ℕ) :
    Gana (n+vuelta D K*q) d k ↔ Gana n d k := by
  change (∃i≤d,Busca (n+vuelta D K*q) i k) ↔ (∃i≤d,Busca n i k)
  exact exists_congr fun i=>and_congr_right fun t=>misma_fecha (t.trans a) (by omega) q

theorem todo_real (a : Acuerdo D K n) (b : Acuerdo D K (n+vuelta D K*q)) :
    Mismas D K n (n+vuelta D K*q) := by
  intro d u k v
  rw [b d u k v,a d u k v,todo u v q]

theorem todo_fijo (s : Seguro n H) (a : d≤D) (u : d≤H) (v : K≤H)
    (l : K≤d+g) (b : Previa d n ∨ d≤K+1) (q : ℕ) :
    Realiza (n+vuelta D g*q) d K ↔ Realiza n d K := by
  have p : Previa d (n+vuelta D g*q) ∨ d≤K+1 := by
    rcases b with p|t
    · rw [vuelta,mul_assoc];exact Or.inl (sube_previa p a _)
    exact Or.inr t
  rw [fijo (s _ (Nat.le_add_right ..)) u v p,fijo (s n le_rfl) u v b,misma_fecha a l q]

end CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible
#print axioms CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible.corta
#print axioms CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible.misma_fecha
#print axioms CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible.todo
#print axioms CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible.todo_real
#print axioms CodexBAvocetasQuitarElUltimoTritoCuandoLaHoraNoEsPosible.todo_fijo
