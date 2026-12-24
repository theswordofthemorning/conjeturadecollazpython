import CodexBAvocetasCualquierFilaFinitaEnCadaPisoAlto

/- Codex B · R1101 · Avocetas. Cada piso suficientemente alto contiene una racha de cada primer plazo, con los mismos cuatro relojes y reparto único en las dos rachas. La distancia del peso a la altura queda acotada. -/
namespace CodexBAvocetasOchoYNueveEnRachasDeCualquierLargo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas existen)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)
open CodexBAvocetasLosImparesDelBorde (fila mas parte final)
open CodexBAvocetasNoVolverAlTramoImpar (salto)
open CodexBAvocetasTrasladarLasDosReuniones (columna lee cambia borde)
open CodexBAvocetasElBordeVuelveEnUnMapaFinito (extremo finito repite)
open CodexBAvocetasOchoPasosYPesoSinCota (Primero primer_ocho primer_nueve)
open CodexBAvocetasLosRelojesDeLasDosFases (Relojes ocho_relojes nueve_relojes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u w x y z H W L U V N : ℕ} {v : Cuatro}
open CodexBAvocetasLaColaDeImparesEnCadaCopia (sube Cola dentro imita sigue llegada)
open CodexBAvocetasUnaReunionAnteriorNoSePuedeOcultar (despues cita acierto)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasQueParidadPermiteLaLlegada (tres)
open CodexBAvocetasLaFirmaYElPrimerPlazoDeLaCopia (firma Exacto Par plazo par)
open CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos (vuelta)
open CodexBAvocetasElegirLaFaseEnCadaAltura (Preparada prepara elige Serie forma escoge)
open CodexBAvocetasElBordeVuelveEnUnMapaFinito (tabla)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasCualquierFilaFinitaEnCadaPisoAlto (Perfil perfil tramo)

def Franja (L d t C : ℕ) :=
  ∃ w i, d<w+C ∧ w≤d ∧ 0 < i ∧ ∀j≤L,
    Firma d (i+j) w (3^w-1) ∧ Exacto d t (numero 0 1 d (i+j)) ∧
    Par d t (numero 0 1 d (i+j))

theorem franja {P C : ℕ} (g : Preparada L W H) (a : e<P) (b : 4*(H+P)+3*t+3≤d)
    (l : 4≤t) (r : H+P≤C)
    (f : ∀w≥3, w%P=e → Primero w t ∧ Relojes w t) :
    Franja L d t C := by
  obtain ⟨h,n,i,rfl,u,z,p,q,x,y⟩ := escoge g a b
  have v := g.orden
  obtain ⟨s,m⟩ := f (W+n) (by omega) q
  refine ⟨W+n,i,by omega,by omega,x,fun j k=>?_⟩
  obtain ⟨c,co⟩ := y j k
  exact ⟨c,plazo co l p s,par co (by omega) p m⟩

theorem ambas (g : Preparada L W H) (b : 4*(H+128)+30≤d) :
    Franja L d 8 (H+128) ∧ Franja L d 9 (H+128) := by
  constructor
  · apply franja g (by decide : 30<64) (by omega) (by decide) (by omega)
    intro w h a
    have p := (primer_ocho h).mpr a
    exact ⟨p,ocho_relojes h p⟩
  apply franja g (by decide : 78<128) (by omega) (by decide) (by omega)
  intro w h a
  have p := (primer_nueve h).mpr a
  exact ⟨p,nueve_relojes h p⟩

theorem cada_piso (L : ℕ) : ∃ C, ∀ d, 4*C+30≤d → Franja L d 8 C ∧ Franja L d 9 C := by
  obtain ⟨W,H,g⟩ := prepara L
  exact ⟨H+128,fun _ h=>ambas g h⟩

end CodexBAvocetasOchoYNueveEnRachasDeCualquierLargo
#print axioms CodexBAvocetasOchoYNueveEnRachasDeCualquierLargo.franja
#print axioms CodexBAvocetasOchoYNueveEnRachasDeCualquierLargo.ambas
#print axioms CodexBAvocetasOchoYNueveEnRachasDeCualquierLargo.cada_piso
