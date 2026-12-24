import CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto

/- Codex B · R1910 · Avocetas. La existencia de un atajo equivale a una reunión de igual peso y reloj en la franja de fases con separación cuatro módulo seis. -/
namespace CodexBAvocetasUnaSolaDistanciaAdmisibleDecideTodosLosHorizontesGrandes
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (factor fase)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (exacto)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa activa iguala)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva (entra)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior resta bajo orden perfil Extremo)
open CodexBAvocetasCadaRamaInversaIncluyeLasMasCortas (retrocede desde preparados)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo divide)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (SinAtajo ConAtajo)
open CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival (anterior presion reloj filtra)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (escala Franja limites entra_en_franja parte coincide)
open CodexBAvocetasDosPasosFijanElRestoDeLaGuia (pesos paridades recorte)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela impar_primero recorta iguala_pesos traslada)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (mas_peso diferencia intervalo distancia inicial)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso Falla en_el_reloj hay_primer_caso suficiente)
open CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio (cuando separacion unica quedan muchas)
open CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto (Junta eleva reduce misma extiende)

theorem devuelve (p : Activa (M+1)) (l : L≤M)
    (w : Franja (escala M) L n) (u : Junta L n j) (a : j%3=1) : Atajo (M+1) := by
  intro y e
  obtain ⟨z,t,r,q⟩ := recorte p e
  have s := extiende ((misma w (coincide q p) l).mp u) l
  obtain ⟨x,b,c⟩ := entra (show (z+j)%3=2 by omega)
  refine ⟨M+1,le_rfl,x,by rw [iterar,iterar,c,←s.1,r],Or.inl ?_⟩
  have v := (piso (M+1)).lt_of_ne (distinta M _)
  have g : peso (M+1) x=minimo (M+1) := by
    rw [peso,c,b,←s.2,iguala_pesos q,preparados p]
    omega
  simpa only [g,show peso 0 y=0 by rw [peso],pow_zero,mul_one,one_mul] using v

theorem repite (w : Franja α L n) (u : Junta L n j) (a : j%3=1) :
    ∃B>0,∀m,∃M,m≤M ∧ M<m+B ∧ Activa (M+1) ∧ Atajo (M+1) := by
  obtain ⟨B,t,h⟩ := muchas w
  refine ⟨L+B,by omega,fun m=>?_⟩
  obtain ⟨M,b,c,p,q⟩ := h (m+L)
  exact ⟨M,by omega,by omega,p,devuelve p (by omega) q u a⟩

theorem exacta : ConAtajo ↔ ∃j,Falla j := by
  constructor
  · rintro ⟨H,t⟩
    obtain ⟨L,j,_,_,a⟩ := hay_primer_caso t
    exact ⟨j,L,a⟩
  rintro ⟨j,L,a,α,n,w,h⟩
  obtain ⟨_,_,t⟩ := repite w (show Junta L n j from ⟨h.1,h.2.1⟩) (by omega)
  obtain ⟨M,_,_,_,v⟩ := t 0
  exact ⟨_,v⟩

end CodexBAvocetasUnaSolaDistanciaAdmisibleDecideTodosLosHorizontesGrandes
#print axioms CodexBAvocetasUnaSolaDistanciaAdmisibleDecideTodosLosHorizontesGrandes.devuelve
#print axioms CodexBAvocetasUnaSolaDistanciaAdmisibleDecideTodosLosHorizontesGrandes.repite
#print axioms CodexBAvocetasUnaSolaDistanciaAdmisibleDecideTodosLosHorizontesGrandes.exacta
