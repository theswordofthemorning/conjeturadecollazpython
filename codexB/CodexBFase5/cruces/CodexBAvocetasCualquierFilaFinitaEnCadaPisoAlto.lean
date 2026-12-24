import CodexBAvocetasElegirLaFaseEnCadaAltura

/- Codex B · R1100 · Avocetas. Todas las fases de un tramo finito de plazos de la última columna se reproducen dentro de cada altura suficientemente grande, con el largo elegido y el peso a distancia acotada de la altura. -/
namespace CodexBAvocetasCualquierFilaFinitaEnCadaPisoAlto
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

def Perfil (N e d i : ℕ) := ∀ t, 3≤t → t≤N →
  (acierta (d+t) (numero 0 1 d i)=true ↔ tabla t (e%vuelta t)=true)

theorem perfil (g : Cola H W n v) (a : (W+n)%vuelta N=e) (b : 3*(N+H)+3≤W+n)
    (l : 3≤t) (u : t≤N) :
    acierta (H+n+t) v=true ↔ tabla t (e%vuelta t)=true := by
  have z : vuelta t∣vuelta N := pow_dvd_pow (2 : ℕ) (by omega : t-2≤N-2)
  rw [acierto g l (by omega),finito l (by omega),←a,Nat.mod_mod_of_dvd _ z]

theorem tramo (g : Preparada L W H) (a : e<vuelta N) (b : 4*(H+vuelta N)+3*N+3≤d) :
    ∃ w i, d<w+(H+vuelta N) ∧ w≤d ∧ w%vuelta N=e ∧ 0 < i ∧
      ∀j≤L, Firma d (i+j) w (3^w-1) ∧ Perfil N e d (i+j) := by
  obtain ⟨h,n,i,rfl,l,u,v,c,r,f⟩ := escoge g a b
  have w := g.orden
  refine ⟨W+n,i,by omega,by omega,c,r,fun j x=>⟨(f j x).1,?_⟩⟩
  intro t p q
  exact perfil (f j x).2 c v p q

theorem todos (L : ℕ) : ∃ H, ∀ N e d, e<vuelta N → 4*(H+vuelta N)+3*N+3≤d →
    ∃ w i, d<w+(H+vuelta N) ∧ w≤d ∧ w%vuelta N=e ∧ 0 < i ∧
      ∀j≤L, Firma d (i+j) w (3^w-1) ∧ Perfil N e d (i+j) := by
  obtain ⟨W,H,g⟩ := prepara L
  exact ⟨H,fun _ _ _ a b=>tramo g a b⟩

end CodexBAvocetasCualquierFilaFinitaEnCadaPisoAlto
#print axioms CodexBAvocetasCualquierFilaFinitaEnCadaPisoAlto.perfil
#print axioms CodexBAvocetasCualquierFilaFinitaEnCadaPisoAlto.tramo
#print axioms CodexBAvocetasCualquierFilaFinitaEnCadaPisoAlto.todos
