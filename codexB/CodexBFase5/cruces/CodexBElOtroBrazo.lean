import CodexBHastaLaUltimaV
import CodexBAisladoDeLasUves

/- Codex B · Cuando se puede tachar a Y en la fecha 28 con
   18 impares, ninguna pieza antigua puede partir de Y. -/
namespace CodexBElOtroBrazo
open Salidas (T iterar sumar)
open CodexBNudoDeV (En cuatro)
open CodexBUltimoBrazo (V)
open CodexBEncuentroDieciseis (en toca_antes)
open CodexBRedAmpliada (via)
open CodexBNudoCorto (Nudo)
open CodexBDosExcepciones (Cita)
open CodexBDeCualquierPadreACualquiera (Cruce)
open CodexBTextoDeUves (Pieza enlace)
open CodexBPrevioDeV (previo)
open CodexBRedDeOmar (Minima incluye)
open CodexBAisladoDeLasUves (aislado minimo)
open CodexBRutaAbierta (primera vacia)
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {x y z r s : ℕ} {d : Pieza}

theorem par (p : En r x) : V x%2=0 := by have := cuatro p;unfold V;omega

theorem uno (p : En r x) : T (V x)=T x ∧ T x%2=1 := by
  have t := cuatro p
  rw [T,T,V];split_ifs <;> omega

theorem no_doble (p : Cruce y x) (n : Nudo r s y z) : False := by
  have g := (uno (en p.menor)).2
  rw [←p.cita,n.2.2.2,par n.2.1] at g
  contradiction

theorem no_simple (p : Cruce y x) (c : Cita r s 14 y z) : False := by
  have k : y<z := CodexBSufijoDeCinco.orden (d:=.una r s) c
  have t : iterar 16 z=iterar 3 x := by
    have e := p.cita
    rw [show 28=14+14 by rfl,sumar,c.2.2,iterar,(uno c.2.1).1] at e
    rw [show 16=14+2 by rfl,sumar,show iterar 14 z=T x by rw [iterar];exact e]
    rw [show 3=1+2 by rfl,sumar,show iterar 1 x=T x by rw [iterar,iterar]]
  exact (p.orden.trans k).not_ge (toca_antes (via c.2.1) p.menor (by decide) t)

theorem sin_salida (p : Cruce y x) (a : enlace d y z) : False := by
  cases d with
  | una _ _ => exact no_simple p a
  | dos _ _ => exact no_doble p a

theorem solo (p : Cruce y x) (e : ¬previo y) : aislado y := by
  rintro v ⟨w,_,_,a,b⟩
  rcases primera a with ⟨rfl,_⟩|⟨_,_,_,_,g,_⟩
  · exact (vacia b e).1.symm
  exact (sin_salida p g).elim

theorem antigua (p : Cruce y x) : Minima y ↔ ¬previo y := by
  constructor
  · rintro a ⟨d,z,h⟩
    exact (CodexBSufijoDeCinco.orden h).not_ge
      (a z (CodexBRedDeOmar.simetrica (incluye h)))
  exact fun h=>minimo (solo p h)

theorem aislada (p : Cruce y x) : Minima y ↔ aislado y :=
  ⟨fun a=>solo p ((antigua p).mp a),minimo⟩

end CodexBElOtroBrazo
#print axioms CodexBElOtroBrazo.no_doble
#print axioms CodexBElOtroBrazo.no_simple
#print axioms CodexBElOtroBrazo.sin_salida
#print axioms CodexBElOtroBrazo.antigua
#print axioms CodexBElOtroBrazo.aislada
