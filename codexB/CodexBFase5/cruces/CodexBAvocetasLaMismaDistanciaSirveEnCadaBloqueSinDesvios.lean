import CodexBAvocetasParaUsarUnaDistanciaBastaUnaVentanaLimpia

/- Codex B · R1937 · Avocetas. En cualquier trayectoria hay una llegada por comparación con el mismo reloj rival si los pesos son mínimos en un bloque bastante largo. -/
namespace CodexBAvocetasLaMismaDistanciaSirveEnCadaBloqueSinDesvios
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

theorem coloca (v : Ventana s L n) (p : Activa (s+1)) (t : 0<s)
    (h : Franja (1/fase (s+1)) L x) (a : Junta L x j) (b : j%3=1) :
    Mejor n (s+1+L) (L+1) := by
  have z := (misma h (tramo v t p) le_rfl).mp a
  have r := resto v t p
  obtain ⟨y,c,e⟩ := CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva.entra (show (iterar (s+1) n+j)%3=2 by omega)
  refine ⟨y,by rw [iterar,e,←z.1,←sumar],Or.inl ?_⟩
  have u : peso (L+1) y=peso L (iterar (s+1) n)+1 := by rw [peso,e,←z.2,c];omega
  have g : 3^peso (s+1) n<3*2^s := by
    rw [v (s+1) (by omega) (by omega),(reloj t).mp p]
    exact estricto _
  rw [u,suma,pow_add 3,pow_add 2 (s+1) L]
  calc
    _ < 2^(L+1)*(3*2^s*3^peso L (iterar (s+1) n)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right g (by positivity)) (by positivity)
    _ = _ := by rw [pow_succ 2 L,pow_succ 2 s,pow_succ 3];ring

def Cabe (H B : ℕ) := ∀m n,(∀i,m≤ i → i<m+B → peso i n=minimo i) →
  ∃d,m≤d ∧ d<m+B ∧ ∃k≤H,Mejor n d k

theorem dentro (u : Escapa H) : ∃B>0,Cabe H B := by
  obtain ⟨L,j,l,_,a,α,x,h,f⟩ := u
  obtain ⟨B,_,g⟩ := recurrente h
  refine ⟨B+L+2,by omega,fun m n v=>?_⟩
  obtain ⟨s,t,p,q,y,r⟩ := g (m+1)
  have z : Ventana s L n := fun i b c=>v _ (by omega) (by omega)
  exact ⟨s+1+L,by omega,by omega,L+1,l,coloca z y t r (show Junta L x j from
    ⟨f.1,f.2.1⟩) (by omega)⟩

end CodexBAvocetasLaMismaDistanciaSirveEnCadaBloqueSinDesvios
#print axioms CodexBAvocetasLaMismaDistanciaSirveEnCadaBloqueSinDesvios.coloca
#print axioms CodexBAvocetasLaMismaDistanciaSirveEnCadaBloqueSinDesvios.dentro
