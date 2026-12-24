import CodexBUnaVentanaConReunionFalsa
import CodexBImagenExacta
import CodexBSinRadioDeEncuentro

/- Codex B · R327. Se retrocede por ambas ramas durante un tiempo conocido. En cualquier progresión de viajeros se puede elegir el punto de partida. -/
namespace CodexBTrasladoDelContactoAparente
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBDosRamasQueSubenJuntas (ala natural tipo inicial primer_paso tramo cifra_d disjuntas)
open CodexBNingunMargenConstante (eleva)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBOchoFilas (origen concreta)
open Salidas (T iterar sumar)
open CodexBEncuentroTrasElAscenso (pareja)
open CodexBTriangulacionDeTodasLasRamas (Ve Alcanza)
open CodexBMismoViajeEnCincoLetras (visita identidad)
open CodexBPalabrasDeCincoLetras (avanza)
open IgualdadIdentitaria (Identicos)
open CodexBRelojDeLosTres (recorta)
open CodexBEncuentroTrasElAscenso (doble cuatro)
open CodexBDosRamasQueSubenJuntas (asciende)
open CodexBElGiroDeCuarentaYSiete (rama eleva_menos sube dos)
open CodexBElPasoALaRacha (DosTramos impide)
open CodexBUnaVentanaConReunionFalsa (ventanas tam)
open CodexBEncuentroDieciseis (viajero)
open CodexBRetornoDeLetras (comun)
open CodexBImagenExacta (imagen destinos iguales)
open CodexBSinRadioDeEncuentro (acota)
open Reinicios (peso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z p a b c n i j k r w t M K N : ℕ}
set_option maxHeartbeats 1750000

theorem prolonga (a : i≤N) (b : j≤N) (g : Alcanza x y k) :
    Alcanza (U^[i] x) (U^[j] y) (k+N) := by
  obtain ⟨s,t,l,r,h⟩ := g
  refine ⟨N+s-i,N+t-j,by omega,by omega,?_⟩
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,
    Nat.sub_add_cancel (by omega : i≤N+s),Nat.sub_add_cancel (by omega : j≤N+t),
    Function.iterate_add_apply,h,Function.iterate_add_apply]

theorem pasa (a : i≤N) (b : j≤N) (m : N≤k)
    (g : Igual (U^[i] x) (U^[j] y) (k+N)) (h : ¬Alcanza (U^[i] x) (U^[j] y) (k+N)) :
    Ve x y k ∧ ¬Alcanza x y k :=
  ⟨⟨i,j,a.trans m,b.trans m,fun s l=>g s (by omega)⟩,fun e=>h (prolonga a b e)⟩

theorem visita_en (u : viajero x) (h : 2≤N) (e : iterar N x=z) (l : Sitio z) :
    ∃ i≤N, tiempo (iterar 2 x) i+2=N ∧ U^[i] (iterar 2 x)=z := by
  have v : iterar (N-2) (iterar 2 x)=z := by
    rw [←sumar,show 2+(N-2)=N by omega,e]
  obtain ⟨i,g⟩ := (visita (comun u).1).mp (show Sitio (iterar (N-2) (iterar 2 x)) by rwa [v])
  have := (cotas (iterar 2 x) i).1
  exact ⟨i,by omega,by omega,by rw [←avanza,g,v]⟩

theorem origenes (h : imagen a M N K=destinos) (w : 589824∣M)
    (s : viajero a) (u : 2≤N) (p : Sitio z) :
    ∃ x i, viajero x ∧ 0<x ∧ x%M=a ∧ peso N x=K ∧ iterar N x=z ∧
      i≤N ∧ tiempo (iterar 2 x) i+2=N ∧ U^[i] (iterar 2 x)=z ∧
      x≤2^N*z ∧ z≤2^N*x := by
  have m : z∈imagen a M N K := by
    rw [h]
    change z%3≠0
    unfold Sitio at p
    omega
  obtain ⟨x,t,r,f,b⟩ := m
  have q : viajero x := by
    obtain ⟨d,c⟩ := CodexBImagenExacta.eleva r w
    rw [c];unfold viajero;rw [Nat.add_mul_mod_self_left];exact s
  obtain ⟨i,l,j,k⟩ := visita_en q u b p
  exact ⟨x,i,q,t,r,f,b,l,j,k,by rw [←b];exact acota N x⟩

end CodexBTrasladoDelContactoAparente
#print axioms CodexBTrasladoDelContactoAparente.prolonga
#print axioms CodexBTrasladoDelContactoAparente.pasa
#print axioms CodexBTrasladoDelContactoAparente.visita_en
#print axioms CodexBTrasladoDelContactoAparente.origenes
