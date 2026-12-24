import CodexBAvocetasLasFasesDeUnPrefijoFormanUnIntervaloNoVacio

/- Codex B · R1909 · Avocetas. A igual peso final y mismo largo, la reunión de dos orígenes separados por j depende sólo de sus bits bajos y se prolonga a cualquier fecha mayor. -/
namespace CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto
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

def Junta (L n j : ℕ) := iterar L n=iterar L (n+j) ∧ peso L n=peso L (n+j)

theorem eleva (L n j r : ℕ) : Junta L (n+2^L*r) j ↔ Junta L n j := by
  rw [Junta,add_right_comm n _ j,(alzar ..).1,(alzar ..).1,(alzar ..).2,(alzar ..).2,Junta]
  constructor
  · rintro ⟨t,w⟩
    rw [w] at t
    exact ⟨Nat.add_right_cancel t,w⟩
  rintro ⟨t,w⟩
  exact ⟨by rw [w,t],w⟩

theorem reduce (L n j : ℕ) : Junta L n j ↔ Junta L (n%2^L) j := by
  have e := eleva L (n%2^L) j (n/2^L)
  rwa [Nat.mod_add_div] at e

theorem misma (h : Franja α L n) (z : Franja α M x) (l : L≤M) :
    Junta L n j ↔ Junta L x j := by
  have a : n≡x [MOD 2^L] := CodexBAvocetasUnaPalabraParaCadaListaDePesos.mismo_resto
    fun _ v=>unica h z v (v.trans l)
  exact (reduce ..).trans (by rw [show n%2^L=x%2^L from a];exact (reduce ..).symm)

theorem extiende (h : Junta L n j) (l : L≤M) : Junta M n j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨by rw [sumar,sumar,h.1],by rw [suma,suma,h.1,h.2]⟩

end CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto
#print axioms CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto.eleva
#print axioms CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto.reduce
#print axioms CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto.misma
#print axioms CodexBAvocetasElEncuentroDeDosCopiasSeLeeEnUnSoloResto.extiende
