import CodexBAvocetasLaMismaDistanciaSirveEnCadaBloqueSinDesvios

/- Codex B · R1938 · Avocetas. Cada caso afirmativo hasta H da para cualquier pérdida fija una reunión real con el mismo plazo rival H, para todos los orígenes mayores que uno de largo suficiente. -/
namespace CodexBAvocetasSiUnaDistanciaFuncionaBastaElMismoRelojRivalParaTodoPresupuesto
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (Pausa estricto)
open CodexBAvocetasElRitmoDeLasSegundasClases (no_juntas)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase rango positiva)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa)
open CodexBAvocetasLasDosOrientacionesNoPuedenCoincidir (reloj)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos ConAtajo)
open CodexBAvocetasLaGuiaEnteraCabeEnDosNovenos (corta dos)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta misma)
open CodexBAvocetasLaFaseQueQuedaDespuesDeUnaPausa (respira)
open CodexBAvocetasTodoPerfilAdmisibleVuelveEnLaGuiaDirecta (recurrente)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes (rectangulo limpio)
open CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna (Dos)
open CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura (arbitraria)
open CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo (defectos)
open CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente (todos)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (cima cumbre En)
open CodexBAvocetasUnBloqueLibreDePosicionesDefectuosas (libre pocos_defectos)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R : ℕ}
variable {α β γ ω : ℚ}
open CodexBAvocetasParaUsarUnaDistanciaBastaUnaVentanaLimpia (Ventana pausa resto fase_local tramo)
open CodexBAvocetasLaMismaDistanciaSirveEnCadaBloqueSinDesvios (coloca Cabe dentro)

theorem sin_defectos (p : Cabe H B) (v : En (d+1) ω n) (l : 9*ω≤(k:ℚ))
    (b : (2*k+1)*B≤d+1) : Gana n ((2*k+1)*B) H := by
  obtain ⟨r,u,t⟩ := libre (B:=B) (Nat.lt_succ_of_le (pocos_defectos v l))
  have z := Nat.mul_le_mul_right B (show r+1≤2*k+1 from u)
  rw [Nat.succ_mul] at z
  have h (i : ℕ) (a : r*B≤ i) (c : i<r*B+B) : peso i n=minimo i := by
    have e : i∉defectos (d+1) n := t _ a (by rw [Nat.succ_mul];omega)
    have w := limite v.1 (show i<d+2 by omega)
    exact le_antisymm (le_of_not_gt fun y=>e (mem_filter.mpr
      ⟨mem_range.mpr (by omega),y⟩)) w
  obtain ⟨i,_,f,m⟩ := p _ _ h
  exact ⟨i,by omega,m⟩

theorem largo (k D : ℕ) (g : 0<k) :
    ∃M,D≤M ∧ ∀d,M≤d → ∀n,1<n → ∀ω,9*ω≤(k:ℚ) →
      En (d+1) ω n → borde D<n := by
  let a := max (8*k+2) (borde D)
  refine ⟨max D (k*(2*a+6)),le_max_left ..,fun d h n u ω l v=>?_⟩
  obtain ⟨x,_,m⟩ := hay (d+1)
  have z := v.2
  rw [cumbre m] at z
  have t : 2^a<n := todos u g v.1 m (by linarith only [z,l]) (le_max_left ..)
    ((le_max_right ..).trans h)
  exact lt_of_le_of_lt (le_max_right ..) ((Nat.lt_two_pow_self (n:=a)).trans t)

theorem alto (p : Cabe H B) (l : 9*ω≤(k:ℚ)) (v : En (d+1) ω n)
    (a : (2*k+1)*B≤D) (b : H≤D) (c : D≤d) (t : borde D<n) : Dentro n D H := by
  obtain ⟨e,f,w⟩ := sin_defectos p v l (by omega)
  exact (decide_rectangulo t le_rfl b).mpr ⟨e,f.trans a,w⟩

theorem plazos (u : Escapa H) : Plazos H := by
  obtain ⟨B,_,a⟩ := dentro u
  intro k g
  let D := max ((2*k+1)*B) H
  obtain ⟨M,t,p⟩ := largo k D g
  refine ⟨D,M,fun d b n l ω r v=>?_⟩
  exact alto a r v (le_max_left ..) (le_max_right ..) (t.trans b) (p d b n l ω r v)

end CodexBAvocetasSiUnaDistanciaFuncionaBastaElMismoRelojRivalParaTodoPresupuesto
#print axioms CodexBAvocetasSiUnaDistanciaFuncionaBastaElMismoRelojRivalParaTodoPresupuesto.sin_defectos
#print axioms CodexBAvocetasSiUnaDistanciaFuncionaBastaElMismoRelojRivalParaTodoPresupuesto.largo
#print axioms CodexBAvocetasSiUnaDistanciaFuncionaBastaElMismoRelojRivalParaTodoPresupuesto.alto
#print axioms CodexBAvocetasSiUnaDistanciaFuncionaBastaElMismoRelojRivalParaTodoPresupuesto.plazos
