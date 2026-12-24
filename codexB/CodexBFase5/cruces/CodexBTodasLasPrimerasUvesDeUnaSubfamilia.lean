import CodexBElMapaUniversalDeUnaSubfamilia

/- Codex B · R482. Una fórmula para el conjunto completo de valores de primera V en cualquier subfamilia. La única excepción a la plantilla aritmética es la periodicidad del propio valor. -/
namespace CodexBTodasLasPrimerasUvesDeUnaSubfamilia
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBLaPrimeraUveEntreTodosLosDesfases (Comun)
open CodexBLasUvesAntesDeTodaVuelta (SinVuelta)
open CodexBUnaUveMenosQueSemillas (Viajeros uves simetria)
open CodexBElPrecioDeUnCicloDesconocido (Periodico invierte)
open CodexBNingunaPrimeraUveEsPeriodica (adelante previo libre ninguno)
open CodexBSoloElCicloPuedeFingirUnaUve (candidatos salidas vueltas diagnostico)
open CodexBLasUvesQueYaExistenEnLaVentana (vistas tiempo)
open CodexBLasSalidasSonLaCapaNueva (puntos Alcance antes inclusion suma capa fecha)
open CodexBCopiaSimultanea (D Q A alza cabecera)
open CodexBCincoFechasDeAjuste (prolonga)
open CodexBElMaximoEnUnaSolaProgresion (serie fila)
open CodexBVentanaTernaria (largo)
open CodexBUnImparEnFechaFija (Ajuste recorre)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm LlegaA1 llega_a_1_iff Collatz)
open CodexBAUnaHoraTodosLosDestinos (Banda espera hora prepara todos siguiente unidad viaja rango)
open CodexBContarAristasEnLugarDeParejas (es_bifurca)
open CodexBDeCadaAristaASuOrigen (pasos sale)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas Sitio Dentro impar pares terna fuerza viajan)
open CodexBElMapaUniversalDeUnaSubfamilia (Pareja Visible dentro sincrona realiza)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M P r s q : ℕ} {C S B Z : Finset ℕ}
set_option maxHeartbeats 2200000


def Uve (a b h z : ℕ) := ∃ x y, Pareja a b h x y ∧ z∈uves {x,y}
def Leida (a b h z k : ℕ) := ∃ x y, Pareja a b h x y ∧ z∈vistas {x,y} k

theorem formula (p : viajero a) (l : hora a b h+2≤k) :
    Leida a b h z k ↔ Sitio a b h z ∧ ¬Periodico z := by
  constructor
  · rintro ⟨x,y,t,q⟩
    have w := (diagnostico (viajan p (dentro t))).mp q
    exact ⟨CodexBLosTresLugaresDeUnaCandidata.solo p (dentro t) w.1,w.2⟩
  rintro ⟨s,g⟩
  obtain ⟨x,y,t,q⟩ := realiza p s l
  exact ⟨x,y,t,(diagnostico (viajan p (dentro t))).mpr ⟨q,g⟩⟩

theorem lee (p : viajero a) : Uve a b h z ↔ Sitio a b h z ∧ ¬Periodico z := by
  constructor
  · rintro ⟨x,y,t,e⟩
    exact CodexBLosTresLugaresDeUnaCandidata.general p (dentro t) e
  intro e
  obtain ⟨x,y,t,q⟩ := (formula p (le_refl (hora a b h+2))).mpr e
  exact ⟨x,y,t,CodexBLasUvesQueYaExistenEnLaVentana.todas.mpr ⟨_,q⟩⟩

theorem finito (p : viajero a) (l : hora a b h+2≤k) :
    Uve a b h z ↔ Leida a b h z k := (lee p).trans (formula p l).symm

theorem general (p : viajero a) (g : Dentro a b h S) (u : z∈uves S) : Uve a b h z :=
  (lee p).mpr (CodexBLosTresLugaresDeUnaCandidata.general p g u)

theorem dos (p : viajero a) (u : DosRamas z) : Uve a b h z ↔ ¬Periodico z :=
  (lee p).trans (and_iff_right (Or.inl u))

theorem sincrona_primera (s : DosRamas z) (g : ¬Periodico z) (l : hora a b h≤k) :
    ∃ x y, Pareja a b h x y ∧ Comun x y (k+1) (k+1) ∧ iterar (k+1) x=z ∧
      peso k x=peso (D b) a+1 ∧ peso k y=peso (D b) a+1 := by
  obtain ⟨x,y,p,t,u,m,v⟩ := sincrona s l
  obtain ⟨_,_,_,w,r⟩ := terna s
  have f : iterar (k+1) x=z := by rw [paso,t,pares]
  have e : iterar (k+1) y=z := by rw [paso,u,w]
  exact ⟨x,y,p,CodexBLaPrimeraUveAntesDeLaFecha.doble (libre (by rwa [f]))
    (libre (by rwa [e])) (f.trans e.symm) (by rwa [t,u]),f,m,v⟩

theorem nucleo (p : viajero a) (v : viajero x) (t : DosRamas z) :
    Uve a b h z ↔ Uve x i j z := (dos p t).trans (dos v t).symm

end CodexBTodasLasPrimerasUvesDeUnaSubfamilia
#print axioms CodexBTodasLasPrimerasUvesDeUnaSubfamilia.formula
#print axioms CodexBTodasLasPrimerasUvesDeUnaSubfamilia.lee
#print axioms CodexBTodasLasPrimerasUvesDeUnaSubfamilia.finito
#print axioms CodexBTodasLasPrimerasUvesDeUnaSubfamilia.general
#print axioms CodexBTodasLasPrimerasUvesDeUnaSubfamilia.dos
#print axioms CodexBTodasLasPrimerasUvesDeUnaSubfamilia.sincrona_primera
#print axioms CodexBTodasLasPrimerasUvesDeUnaSubfamilia.nucleo
