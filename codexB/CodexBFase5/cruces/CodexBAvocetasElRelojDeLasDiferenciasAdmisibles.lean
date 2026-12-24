import CodexBAvocetasElPeriodoCortoEnLasVentanasDeAcuerdo

/- Codex B · R1855 · Avocetas. La fecha activa es la que coloca la primera potencia de tres suficiente a menos de tres medios de la potencia de dos, incluido el extremo. -/
namespace CodexBAvocetasElRelojDeLasDiferenciasAdmisibles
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

def Activa (s : ℕ) := 2^s≤3^tritos s

theorem activa (a : 2^s≤3^z) (b : 2*3^z≤3*2^s) :
    Activa s ∧ minimo s=z ∧ tritos s=z := by
  have t := acota b
  have v : Activa s := a.trans (Nat.pow_le_pow_right (by decide) t)
  have p (w : ℕ) (u : 2^s≤3^w) (h : 2*3^w≤3*2^s) : minimo s=w := by
    apply unica
    · rw [factor,div_lt_div_iff₀ (by norm_num) (by positivity),one_mul]
      have r : 3^w<2^s*3 := by
        have : 0<2^s := by positivity
        omega
      exact_mod_cast r
    rw [factor,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast u
  exact ⟨v,p _ a b,(p _ v (cabe s).1).symm.trans (p _ a b)⟩

theorem iguala (t : Activa s) : minimo s=tritos s :=
  (activa t (cabe s).1).2.1

theorem inferior (t : Opcion n d k x) : 2^k*3^peso d n≤2^d*3^peso k x :=
  t.2.elim le_of_lt (fun q=>q.1.le)

theorem fase_mayor (s : ℕ) : Activa s ↔ 2/3≤fase s := by
  rw [fase,factor,le_div_iff₀ (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by norm_num),mul_comm _ (3:ℚ)]
  constructor
  · intro t
    rw [iguala t]
    exact_mod_cast (cabe s).1
  intro b
  have q : 2*3^minimo s≤3*2^s := by exact_mod_cast b
  exact (activa (piso s) q).1

theorem compatible (m : Inicial n d d x) :
    peso d x=peso d n := by
  have a := inferior m.1
  have u := exceso m (g:=0) le_rfl
  rw [show tritos 0=0 by decide] at u
  exact le_antisymm u ((Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
    (Nat.le_of_mul_le_mul_left a (by positivity)))

end CodexBAvocetasElRelojDeLasDiferenciasAdmisibles
#print axioms CodexBAvocetasElRelojDeLasDiferenciasAdmisibles.activa
#print axioms CodexBAvocetasElRelojDeLasDiferenciasAdmisibles.iguala
#print axioms CodexBAvocetasElRelojDeLasDiferenciasAdmisibles.inferior
#print axioms CodexBAvocetasElRelojDeLasDiferenciasAdmisibles.fase_mayor
#print axioms CodexBAvocetasElRelojDeLasDiferenciasAdmisibles.compatible
