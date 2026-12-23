import CodexBIntermedioNecesario
import CodexBCuentaCatorce

/- Codex B · Criterio completo para insertar un padre en el paso
   14 de la regla fija de 28. La existencia para una sola pareja
   fuerza la existencia para todas y determina el padre insertado. -/
namespace CodexBCorteExacto
open Salidas Reinicios CodexBArranque CodexBUltimoBrazo
open CodexBDosExcepciones CodexBCorteCatorce CodexBDoceIntermedios
open CodexBDosPorCatorce CodexBIntermedioNecesario CodexBCuentaCatorce
open CodexBNudoCorto (Nudo)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s m x y z t a : ℕ}

theorem pertenece_si (h : Nudo r s x z) (w : Cita r m 14 x y) : (r,s)∈pares := by
  have f := necesario w
  obtain ⟨k,e⟩ := segundo h w
  have g := necesario k
  have p := w.1.1
  have q := h.2.1.1
  have u := w.2.1.1
  have a : m%9≠6 := fun l=>(CodexBCuentaCatorce.datos p).1 (by rwa [l] at f)
  have b : s%9≠6 := fun l=>(CodexBCuentaCatorce.datos u).1 (by rwa [l] at g)
  have d : s%9≠0 := by
    intro l
    apply (CodexBCuentaCatorce.datos u).2
    rw [e,CodexBCincoPuertas.puerta,l,ite_eq_left rfl]
  have v := (rasgo (CodexBPadresAltos.todas u)).2.1
  have j := (rasgo (CodexBPadresAltos.todas q)).2.1
  exact pertenece.mpr ⟨p,q,by unfold columna;omega,_,by unfold fila;omega,f⟩

theorem solo_uno (a : Cita r m 14 x y) (b : Cita r s 14 x t) : m=s ∧ y=t := by
  have h := a.2.2.symm.trans b.2.2
  have c : y=t := by rw [V,V] at h;omega
  exact ⟨by rw [←a.2.1.2,←b.2.1.2,c],c⟩

theorem todas (h : Nudo r s x z) :
    (r,s)∈pares ↔ ∃! w : ℕ × ℕ, Cita r w.1 14 x w.2 ∧ Cita w.1 s 14 w.2 z := by
  constructor
  · intro c
    obtain ⟨p,q,b,a,f,g⟩ := pertenece.mp c
    obtain ⟨y,u,v⟩ := (inserta p q f b g).mp h
    refine ⟨⟨_,y⟩,⟨u,v⟩,fun i l=>?_⟩
    exact Prod.ext (solo_uno l.1 u).1 (solo_uno l.1 u).2
  · rintro ⟨w,l,_⟩
    exact pertenece_si h l.1

theorem alguna : (r,s)∈pares ↔ ∃ x y z m, Nudo r s x z ∧ Cita r m 14 x y := by
  constructor
  · intro c
    have p := pertenece.mp c
    obtain ⟨u,_,v,_,h⟩ := CodexBNudoCorto.sale p.1 p.2.1
    obtain ⟨w,a,_⟩ := (todas (h 0)).mp c
    exact ⟨_,_,_,_,h 0,a.1⟩
  · rintro ⟨x,y,z,m,h,l⟩
    exact pertenece_si h l

end CodexBCorteExacto
#print axioms CodexBCorteExacto.pertenece_si
#print axioms CodexBCorteExacto.solo_uno
#print axioms CodexBCorteExacto.todas
#print axioms CodexBCorteExacto.alguna
