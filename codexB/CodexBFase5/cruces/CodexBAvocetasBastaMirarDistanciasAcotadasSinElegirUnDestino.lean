import CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis

/- Codex B · R1907 · Avocetas. Hasta H basta excluir las distancias cuatro módulo seis con ocho veces la distancia a lo sumo tres veces (H menos uno). La prueba vale en todas las fases. -/
namespace CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino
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

def Caso (j L : ℕ) := j%6=4 ∧ ∃α n,Franja α L n ∧ Paralela L n (n+j)
def Falla (j : ℕ) := ∃L,Caso j L

theorem en_el_reloj (e : Extremo (H+1) y) (b : Busca y 0 H) :
    ∃L j,L+1≤H ∧ 8*j≤3*L ∧ Caso j L := by
  obtain ⟨k,l,x,m⟩ := existe_inicial b
  have t := CodexBAvocetasElPrimerRivalDelPropioDestino.positiva m.1
  obtain ⟨L,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  obtain ⟨n,j,_,_,a,c,w,h⟩ := inicial (retrocede e (by omega)) m
  exact ⟨L,j,l,c,a,_,n,w,h⟩

theorem hay_primer_caso (t : Atajo H) : ∃L j,L+1≤H ∧ 8*j≤3*L ∧ Caso j L := by
  obtain ⟨y,e⟩ := CodexBAvocetasLaGuiaLeidaHaciaAtras.existe (H+1)
  exact en_el_reloj e (t _ e)

theorem suficiente (z : ∀j,j%6=4 → 8*j≤3*(H-1) → ¬Falla j) : Dura H := by
  intro y e b
  obtain ⟨L,j,l,c,h⟩ := en_el_reloj e b
  exact z j h.1 (by omega) ⟨L,h⟩

end CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino
#print axioms CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino.en_el_reloj
#print axioms CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino.hay_primer_caso
#print axioms CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino.suficiente
