import CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil

/- Codex B · R1904 · Avocetas. Antes del perfil de largo L hay un paso impar y uno par. Su resultado tiene resto uno módulo tres. -/
namespace CodexBAvocetasDosPasosFijanElRestoDeLaGuia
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

theorem pesos (a : Activa (L+1)) :
    inferior (L+1)=inferior L ∧ inferior (L+2)=inferior L+1 := by
  have h := preparados a
  have r := resta (show 0<L+1 by omega)
  have t := orden (by omega : L+1≤L+2)
  have v := (bajo (L+2)).1
  have w := (bajo (L+2)).2
  have p := (bajo L).1
  have u := (piso (L+1)).lt_of_ne (distinta L _)
  rw [h,pow_succ] at u
  rw [pow_succ (2:ℕ) (L+1)] at v w
  have d : inferior L+1≤ inferior (L+2) := by
    by_contra! f
    have e := Nat.pow_le_pow_right (by decide : 0<3) (show inferior (L+2)+1≤ inferior L+1 by omega)
    rw [pow_succ (3:ℕ) (inferior L)] at e
    rw [pow_succ (2:ℕ) L] at w
    omega
  have b : inferior (L+2)< inferior L+2 := by
    by_contra! f
    have e := Nat.pow_le_pow_right (by decide : 0<3) f
    rw [pow_succ (3:ℕ) (inferior L+1),pow_succ] at e
    have z : 0<3^inferior L := by positivity
    omega
  omega

theorem paridades (h : Activa (L+1)) (w : ∀i≤L+2,peso i u=perfil (L+2) i) :
    u%2=1 ∧ T u%2=0 := by
  have a := w 1 (by omega)
  have b := w 2 (by omega)
  rw [peso,peso,perfil,show L+2-1=L+1 by omega] at a
  rw [peso,peso,peso,perfil,show L+2-2=L by omega] at b
  have r := pesos h
  omega

theorem recorte (h : Activa (L+1)) (e : Extremo (L+2) y) :
    ∃n,n%3=1 ∧ iterar L n=y ∧ ∀i≤L,peso i n=perfil L i := by
  obtain ⟨u,t,w⟩ := e
  obtain ⟨a,b⟩ := paridades h w
  refine ⟨iterar (L+2-L) u,?_,by rw [←sumar,Nat.sub_add_cancel (by omega),t],
    fun _ l=>desde w (by omega) l⟩
  rw [show L+2-L=2 by omega,iterar,iterar,iterar,T,ite_eq_left b]
  rw [T,ite_eq_right (by omega : u%2≠0)] at *
  omega

end CodexBAvocetasDosPasosFijanElRestoDeLaGuia
#print axioms CodexBAvocetasDosPasosFijanElRestoDeLaGuia.pesos
#print axioms CodexBAvocetasDosPasosFijanElRestoDeLaGuia.paridades
#print axioms CodexBAvocetasDosPasosFijanElRestoDeLaGuia.recorte
