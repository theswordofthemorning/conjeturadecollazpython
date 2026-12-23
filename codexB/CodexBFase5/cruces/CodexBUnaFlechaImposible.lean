import CodexBSeisTablas
import CodexBTresTritosDeReserva

/- Codex B · Prueba de que a veces hace falta un rodeo si se
   pide que los dos extremos sean mínimos en la red de dieciséis. -/
namespace CodexBUnaFlechaImposible
open Salidas (iterar T sumar)
open Reinicios (alzar peso)
open CodexBArranque (Padre P)
open CodexBNudoDeV (En origen dentro)
open CodexBUltimoBrazo (V)
open CodexBOncePasosDeV (sirve)
open CodexBTablaDeOnce (opciones)
open CodexBCruceVeintisiete (por)
open CodexBDeCualquierPadreACualquiera (Cruce)
open CodexBUnResiduoPorSalida (destino iguales)
open CodexBEncuentroDieciseis (minima cierto)
open CodexBRedAmpliada (via)
open CodexBAccesoCita (entrada)
set_option maxHeartbeats 40000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {x y q : ℕ}

theorem datos : Padre 91 ∧ Padre 2715 ∧ Padre 136863 ∧
    peso 16 91=11 ∧ (opciones 11 6)=[927] := by unfold Padre;decide +kernel

theorem base : por 91 2715 927 (P 91 49444940) (P 2715 47574398) := by
  refine ⟨dentro datos.1 _,dentro datos.2.1 _,?_,by decide +kernel⟩
  have e : iterar 16 (P 91 49444940)%2048=927 := by decide +kernel
  exact ⟨_,by rw [←e,Nat.mod_add_div]⟩

theorem valores : peso 27 (P 91 49444940)=18 ∧
    peso 5 (P 2715 587)=4 ∧ peso 16 (P 136863 183)=12 ∧
    iterar 5 (P 2715 587)=iterar 16 (P 136863 183) := by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem sufijo (p : sirve (peso 16 91) q (V 2715%27)) : q=927 := by
  rw [datos.2.2.2.1,show V 2715%27=3*6+1 by decide] at p
  have b : q∈opciones 11 6 :=
    List.mem_filter.mpr ⟨List.mem_range.mpr p.1,decide_eq_true p⟩
  rwa [datos.2.2.2.2,List.mem_singleton] at b

theorem resto (a : En 91 y) (b : En 2715 x) (g : Cruce y x) :
    ∃ n, x=P 2715 (587+3^8*n) := by
  obtain ⟨q,h,c⟩ := (CodexBTodasLasSalidas.iff a b).mp g
  rw [sufijo h] at c
  have u := destino c base
  rw [origen a] at u
  have i : y/589824%2^27=49444940 :=
    Eq.trans (iguales u) (Nat.mod_eq_of_lt (by decide))
  obtain ⟨k,e⟩ : ∃ k, y=P 91 49444940+2^27*(589824*k) := by
    refine ⟨y/589824/2^27,?_⟩
    have t := Nat.mod_add_div (y/589824) (2^27)
    have f := origen a
    rw [i] at t
    unfold P at *
    omega
  have t := g.vertice
  rw [e,(alzar _ _ _).1,valores.1,base.2.2.2] at t
  refine ⟨7251+3^9*k,?_⟩
  unfold V P at *
  omega

theorem encuentro (n : ℕ) : iterar 5 (P 2715 (587+3^8*n))=
    iterar 16 (P 136863 (183+2^11*n)) := by
  rw [show P 2715 (587+3^8*n)=P 2715 587+2^5*(2^11*9*3^8*n) by unfold P;ring,
    show P 136863 (183+2^11*n)=P 136863 183+2^16*(9*2^11*n) by unfold P;ring,
    (alzar _ _ _).1,(alzar 16 _ _).1,valores.2.1,valores.2.2.1,valores.2.2.2]
  ring

theorem imposible (a : En 91 y) (b : En 2715 x) (g : Cruce y x) : ¬minima x := by
  obtain ⟨n,e⟩ := resto a b g
  subst x
  intro f
  exact cierto f _ (entrada.mpr ⟨g.menor,via (dentro datos.2.2.1 _),5,by decide,encuentro n⟩)

end CodexBUnaFlechaImposible
#print axioms CodexBUnaFlechaImposible.resto
#print axioms CodexBUnaFlechaImposible.encuentro
#print axioms CodexBUnaFlechaImposible.imposible
