import CodexBAvocetasLaColaDeImparesEnCadaCopia

/- Codex B · R1097 · Avocetas. Si un reloj termina antes de entrar en la cola, se empujan los dos hasta su comienzo y se aplica la separación de la última columna con el aumento exacto de reloj. -/
namespace CodexBAvocetasUnaReunionAnteriorNoSePuedeOcultar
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

theorem despues (g : Cola H W n v) (p t : ℕ) :
    iterar (H+n+t) (v p)=iterar (W+n+t) (fila (2^(W+n)) p) := by
  rw [add_assoc,add_assoc W,sigue g]

theorem fuera (g : Cola H W n v) (A : 3≤t) (D : 3*(t+H)+3≤W+n)
    (P : p≤3) (Q : q≤3) (c : a≤H+n) :
    iterar a (v q)≠iterar (H+n+t) (v p) := by
  intro f
  rw [despues g] at f
  rcases le_total H a with l|l
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [sigue g] at f
    exact salto A (by omega : 3*t+3≤W+n) P Q (by omega : W+j≤W+n) f
  have e := congrArg (iterar (H-a)) f
  rw [←sumar,←sumar,Nat.add_sub_of_le l,g q,add_assoc (W+n)] at e
  exact salto (by omega : 3≤t+(H-a)) (by omega : 3*(t+(H-a))+3≤W+n) P Q
    (by omega : W≤W+n) e

theorem cita (g : Cola H W n v) (A : 3≤t) (D : 3*(t+H)+3≤W+n) (P : p≤3) (Q : q≤3) :
    Cita (H+n+t) (v p) (v q) ↔ Cita t (fila (3^(W+n)) p) (fila (3^(W+n)) q) := by
  constructor
  · rw [puntas]
    rintro (⟨a,h,e⟩|⟨b,h,e⟩)
    · have u : H+n≤a := le_of_not_ge fun c=>fuera g A D Q P c e
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le u
      rw [sumar,llegada g,sumar,llegada g] at e
      exact ⟨i,by omega,t,le_rfl,e⟩
    have u : H+n≤b := le_of_not_ge fun c=>fuera g A D P Q c e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [sumar,llegada g,sumar,llegada g] at e
    exact ⟨t,le_rfl,j,by omega,e.symm⟩
  rintro ⟨i,u,j,r,e⟩
  exact ⟨H+n+i,by omega,H+n+j,by omega,by rw [sumar,llegada g,sumar,llegada g,e]⟩

theorem acierto (g : Cola H W n v) (A : 3≤t) (D : 3*(t+H)+3≤W+n) :
    acierta (H+n+t) v=true ↔ extremo (W+n) t=true := by
  unfold extremo
  rw [borde A (by omega)]
  exact lee fun _ p _ q=>cita g A D p q

end CodexBAvocetasUnaReunionAnteriorNoSePuedeOcultar
#print axioms CodexBAvocetasUnaReunionAnteriorNoSePuedeOcultar.despues
#print axioms CodexBAvocetasUnaReunionAnteriorNoSePuedeOcultar.fuera
#print axioms CodexBAvocetasUnaReunionAnteriorNoSePuedeOcultar.cita
#print axioms CodexBAvocetasUnaReunionAnteriorNoSePuedeOcultar.acierto
