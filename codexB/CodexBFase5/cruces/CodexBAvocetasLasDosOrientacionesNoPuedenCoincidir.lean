import CodexBAvocetasUnSoloCalendarioParaLasDosFechasDeUnaEsquina

/- Codex B · R1859 · Avocetas. Las diferencias activas después del uno son exactamente las pausas de la guía desplazadas un paso. Ningún hueco positivo admite ambas orientaciones. -/
namespace CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir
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

theorem reloj (p : 0<s) : Activa (s+1) ↔ Pausa s := by
  constructor
  · intro t
    by_contra h
    have l := (cabe (s+1)).1
    rw [←iguala t,uno h,pow_succ 3 (minimo s),pow_succ 2 s] at l
    have g := piso s
    have e : 2^s=3^minimo s := by omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    exact distinta i (minimo (i+1)) e
  intro h
  have a : 2*3^minimo (s+1)≤3*2^(s+1) := by
    rw [h,pow_succ]
    have v := estricto s
    omega
  exact (activa (piso _) a).1

theorem salta (p : 0<s) (v : Activa s) : ¬Activa (s+1) := by
  rw [reloj p]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rcases Nat.eq_zero_or_pos i with rfl|q
  · decide +kernel
  exact no_juntas ((reloj q).mp v)

theorem unica_direccion (h : Acuerdo D K n) (u : d≤D) (v : k≤K)
    (e : Esquina n d k) (p : 0<d) (r : d<k)
    (a : Acuerdo B C m) (t : k≤B) (l : d≤C) : ¬Esquina m k d := by
  intro f
  exact salta (by omega : 0<k-d) (despues h u v e r.le) (antes a t l f p r)

theorem cambia (t : 0<s) (h : Activa s) :
    Activa (s+2) ∨ (¬Activa (s+2) ∧ Activa (s+3)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  rcases Nat.eq_zero_or_pos i with rfl|p
  · left;unfold Activa;decide +kernel
  rw [reloj (by omega : 0< i+1+1),reloj (by omega : 0< i+1+2)]
  exact (retorno ((reloj p).mp h)).2

theorem nunca (a : 0<s) : Activa s ∨ Activa (s+1) ∨ Activa (s+2) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  rcases Nat.eq_zero_or_pos i with rfl|p
  · left;unfold Activa;decide +kernel
  rw [reloj p,reloj (by omega : 0< i+1),reloj (by omega : 0< i+1+1)]
  exact aparece i

end CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir
#print axioms CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir.reloj
#print axioms CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir.salta
#print axioms CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir.unica_direccion
#print axioms CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir.cambia
#print axioms CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir.nunca
