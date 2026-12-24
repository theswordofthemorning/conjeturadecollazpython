import CodexBAvocetasDosPasosFijanElRestoDeLaGuia

/- Codex B · R1905 · Avocetas. Una primera llegada pierde el primer paso impar. Queda una reunión de igual reloj y peso en la que todos los pesos parciales del rival son al menos los del perfil. -/
namespace CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales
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

def Paralela (L n x : ℕ) := iterar L n=iterar L x ∧ peso L n=peso L x ∧
  ∀i≤L,peso i n≤peso i x

theorem impar_primero (m : Inicial y 0 (L+1) x) : x%2=1 := by
  have a := (filtra m (show 1≤L+1 by omega)).1
  rw [peso,peso,show minimo 1=1 by decide +kernel] at a
  omega

theorem recorta (m : Inicial y 0 (L+1) x) :
    T x%3=2 ∧ iterar L (T x)=y ∧ peso L (T x)=inferior L := by
  have a := impar_primero m
  have v := m.1.1
  rw [iterar,iterar] at v
  obtain ⟨h,t⟩ := reloj m
  rw [peso,preparados h] at t
  exact ⟨by rw [T];split <;> omega,v,by omega⟩

theorem iguala_pesos (w : ∀i≤L,peso i n=perfil L i) :
    peso L n=inferior L := by
  rw [w _ le_rfl,perfil,Nat.sub_self,show inferior 0=0 by decide +kernel,Nat.sub_zero]

theorem traslada (m : Inicial y 0 (L+1) x)
    (e : iterar L n=y) (w : ∀i≤L,peso i n=perfil L i) : Paralela L n (T x) := by
  obtain ⟨_,b,c⟩ := recorta m
  refine ⟨e.trans b.symm,(iguala_pesos w).trans c.symm,fun i t=>?_⟩
  rcases t.eq_or_lt with rfl|t
  · exact ((iguala_pesos w).trans c.symm).le
  have a := presion m (show 0< i+1 by omega) (by omega)
  rw [peso,peso,show L+1-(i+1)=L-i by omega,resta (by omega : 0<L-i)] at a
  rw [w _ t.le,perfil]
  omega

end CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales
#print axioms CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales.impar_primero
#print axioms CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales.recorta
#print axioms CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales.iguala_pesos
#print axioms CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales.traslada
