import CodexBAvocetasCopiasEnLaFila

/- Codex B · R674 · Avocetas. La reunión libre puede adelantarse a la visita a uno. Se copian todos los relojes y se certifica el primer plazo en el ejemplo corto. -/
namespace CodexBAvocetasFalsosPositivos
open Salidas (iterar)
open CodexBAvocetasFilaDeUves
open CodexBAvocetasQuince (indice)
open CodexBAvocetasCopiasEnLaFila
open CodexBAvocetasCertificado (falta sin_cita)
open CodexBAvocetasCorte (Primero)
open CodexBAvocetasCopias (amplia)
attribute [local irreducible] Salidas.T Salidas.iterar

def Falso (d i : ℕ) := 0 < i ∧ i<2^d ∧ Libre d i 0 ∧ iterar (d+1) (V i)≠1

theorem escala {d i : ℕ} (u : Falso d i) (r : ℕ) :
    Falso (d+6*r) (indice i r) := by
  obtain ⟨p,t,g,b⟩ := u
  exact ⟨positivo p _,CodexBAvocetasCopiasEnLaFila.cabe t _,hereda g _,by rw [ne_eq,←visita,misma,misma,visita];exact b⟩

theorem pequeno : Falso 5 28 := by
  exact ⟨by decide,by decide,⟨8,by decide,10,by decide,by decide +kernel⟩,by decide +kernel⟩

theorem primero (r : ℕ) :
    Primero (6*r+10) (N (5+6*r) (indice 28 r) 2) (N (5+6*r) (indice 28 r) 3) := by
  have u := (escala pequeno r).2.2.1
  rw [Libre,show 5+6*r+5=6*r+10 by omega] at u
  refine ⟨u,fun j b e=>?_⟩
  rw [multiplica,multiplica] at e
  have a : falta 9 (N 5 28 2) (N 5 28 3)=true := by decide +kernel
  exact sin_cita a (6*r) (amplia e (by omega))

theorem veinte (r : ℕ) :
    iterar (6*r+8) (N (5+6*r) (indice 28 r) 2)=20 ∧
    iterar (6*r+10) (N (5+6*r) (indice 28 r) 3)=20 :=
  cita (k:=0) (d:=5) (i:=28) (u:=8) (v:=10) (z:=20) (by decide +kernel) (by decide +kernel) r

theorem lejano : Falso 14 1379 := by
  exact ⟨by decide,by decide,⟨0,by decide,18,by decide,by decide +kernel⟩,by decide +kernel⟩

theorem dieciocho (r : ℕ) :
    iterar (6*r+18) (N (14+6*r) (indice 1379 r) 3)=614654 ∧
      iterar (6*r) (N (14+6*r) (indice 1379 r) 2)=614654 := by
  have f := cita (k:=0) (d:=14) (i:=1379) (u:=0) (v:=18) (z:=614654)
    (by decide +kernel) (by decide +kernel) r
  exact ⟨f.2,f.1⟩

end CodexBAvocetasFalsosPositivos
#print axioms CodexBAvocetasFalsosPositivos.escala
#print axioms CodexBAvocetasFalsosPositivos.pequeno
#print axioms CodexBAvocetasFalsosPositivos.primero
#print axioms CodexBAvocetasFalsosPositivos.veinte
#print axioms CodexBAvocetasFalsosPositivos.lejano
#print axioms CodexBAvocetasFalsosPositivos.dieciocho
