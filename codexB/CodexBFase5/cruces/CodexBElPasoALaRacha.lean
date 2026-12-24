import CodexBReunionesEnUnaRacha

/- Codex B · R323. Si hay un encuentro en la ventana, también lo hay dentro de las dos rachas finales. -/
namespace CodexBElPasoALaRacha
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y p a b c n i j k r L P w t : ℕ} {d e : ℤ}
set_option maxHeartbeats 1750000

def DosTramos (x p n r : ℕ) :=
  (∀ i<p, cifra (U^[i] x)≠3) ∧ Racha (U^[n] x) r

theorem final (a : DosTramos x p n r) (b : n ≤ i) (h : i<n+r) :
    cifra (U^[i] x)=3 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [add_comm,Function.iterate_add_apply]
  exact a.2 _ (by omega)

theorem alcanza (a : DosTramos x p n r) (b : DosTramos y p n r)
    (l : p≤n) (m : n≤k) (t : k≤p+r) (o : k<n+r) (e : Alcanza x y k) :
    Alcanza (U^[n] x) (U^[n] y) r := by
  obtain ⟨i,j,u,v,z⟩ := e
  let d := n-max i j
  have g : U^[i+d] x=U^[j+d] y := by
    rw [add_comm i,add_comm j,Function.iterate_add_apply,Function.iterate_add_apply,z]
  have c : p ≤ i+d ∧ p≤j+d := by
    dsimp [d] at *
    by_cases s : i+(n-max i j)<p
    · exact False.elim (a.1 _ s (by rw [g];exact final b (n:=n) (by omega) (by omega)))
    by_cases q : j+(n-max i j)<p
    · exact False.elim (b.1 _ q (by rw [←g];exact final a (by omega) (by omega)))
    omega
  refine ⟨i+d-p,j+d-p,by dsimp [d];omega,by dsimp [d];omega,?_⟩
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,
    show i+d-p+n=n-p+(i+d) by omega,show j+d-p+n=n-p+(j+d) by omega,
    Function.iterate_add_apply,Function.iterate_add_apply U (n-p) (j+d),g]

theorem impide (u : Sitio x) (v : Sitio y)
    (a : DosTramos x p n r) (b : DosTramos y p n r) (l : p≤n) (m : n≤k)
    (t : k≤p+r) (o : k<n+r) (z : 14*D (U^[n] x)=47*D (U^[n] y)) : ¬Alcanza x y k :=
  fun e=>CodexBReunionesEnUnaRacha.separa (mantiene u n) (mantiene v n)
    a.2 b.2 z (alcanza a b l m t o e)

end CodexBElPasoALaRacha
#print axioms CodexBElPasoALaRacha.final
#print axioms CodexBElPasoALaRacha.alcanza
#print axioms CodexBElPasoALaRacha.impide
