import CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura

/- Codex B · R1936 · Avocetas. Para aprovechar una reunión de largo L basta coincidir con el peso mínimo en L más tres posiciones consecutivas. Antes de la ventana no se impone un patrón. -/
namespace CodexBAvocetasParaUsarUnaDistanciaBastaUnaVentanaLimpia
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

def Ventana (s L n : ℕ) := ∀i,s-1≤ i → i≤s+1+L → peso i n=minimo i

theorem pausa (v : Ventana s L n) (t : 0<s) (a : Activa (s+1)) :
    iterar (s-1) n%2=1 ∧ iterar s n%2=0 := by
  have p := (reloj t).mp a
  have q : ¬Pausa (s-1) := by
    intro z
    have b := no_juntas z
    rw [Nat.sub_add_cancel t] at b
    exact b p
  have b := partes s n
  have c := partes (s-1) n
  rw [Nat.sub_add_cancel t] at c
  unfold Pausa at p q
  rw [Nat.sub_add_cancel t] at q
  rw [v _ (by omega) (by omega),v _ (by omega) (by omega)] at b c
  omega

theorem resto (v : Ventana s L n) (t : 0<s) (a : Activa (s+1)) : iterar (s+1) n%3=1 := by
  obtain ⟨u,p⟩ := pausa v t a
  have z : iterar s n=T (iterar (s-1) n) := by
    have e := sumar (s-1) 1 n
    rwa [Nat.sub_add_cancel t,iterar,iterar] at e
  have g : T (iterar (s-1) n)=(3*iterar (s-1) n+1)/2 := by rw [T,ite_eq_right (by omega)]
  rw [sumar,iterar,iterar,T,ite_eq_left p,z,g]
  rw [z,g] at p
  omega

theorem fase_local (v : Ventana s L n) (l : i≤L) :
    fase (s+1)*inversa i (iterar (s+1) n)=fase (s+1+i) := by
  change factor (s+1) (minimo (s+1))*factor i (peso i (iterar (s+1) n))=
    factor (s+1+i) (minimo (s+1+i))
  rw [←CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos.suma,
    ←v (s+1) (by omega) (by omega),←suma,v _ (by omega) (by omega)]

theorem tramo (v : Ventana s L n) (t : 0<s) (a : Activa (s+1)) :
    Franja (1/fase (s+1)) L (iterar (s+1) n) := by
  obtain ⟨p,q⟩ := respira t a
  refine ⟨p,q,fun i l=>?_⟩
  have u : 0<fase (s+1) := positiva ..
  have e := fase_local v l
  have b := rango (s+1+i)
  rw [le_div_iff₀ u,div_lt_iff₀ u]
  constructor <;> linarith only [e,b.1,b.2]

end CodexBAvocetasParaUsarUnaDistanciaBastaUnaVentanaLimpia
#print axioms CodexBAvocetasParaUsarUnaDistanciaBastaUnaVentanaLimpia.pausa
#print axioms CodexBAvocetasParaUsarUnaDistanciaBastaUnaVentanaLimpia.resto
#print axioms CodexBAvocetasParaUsarUnaDistanciaBastaUnaVentanaLimpia.fase_local
#print axioms CodexBAvocetasParaUsarUnaDistanciaBastaUnaVentanaLimpia.tramo
