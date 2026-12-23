import CodexBDoceIntermedios
import CodexBAgotaSubfamilia

/- Codex B · Identidad de relaciones. La V intermedia puede
   insertarse o tacharse sin cambiar una sola pareja de extremos.
   La identidad vale también para la fila cero. -/
namespace CodexBDosPorCatorce
open Salidas Reinicios CodexBArranque CodexBNudoDeV CodexBUnionCorta
open CodexBAjusteEnlace CodexBFichaCorta CodexBDosExcepciones CodexBCorteCatorce
open CodexBDoceIntermedios CodexBAgotaSubfamilia CodexBUltimoBrazo
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s m x y z t a : ℕ}

def Mitades (r m s x z : ℕ) :=
  ∃ y, Cita r m 14 x y ∧ Cita m s 14 y z

theorem junta (c : iterar 2 m%4096=CodexBCincoPuertas.puerta s)
    (p : Mitades r m s x z) : CodexBNudoCorto.Nudo r s x z := by
  obtain ⟨y,h,k⟩ := p
  have q : iterar 16 x%4096=CodexBCincoPuertas.puerta s := by
    rw [show 16=14+2 by decide,hereda h.2.1 h.2.2 (by decide : 0<2)]
    exact dos h.2.1 c
  refine ⟨h.1,k.2.1,⟨_,by rw [←q,Nat.mod_add_div]⟩,?_⟩
  exact (hereda h.2.1 h.2.2 (by decide : 0<14)).trans k.2.2

theorem iguales (p : Padre r) (q : Padre s) (u : Padre m)
    (g : Envia r (m%9)) (h : Envia m (s%9)) (v : tritos m=9)
    (c : iterar 2 m%4096=CodexBCincoPuertas.puerta s) :
    CodexBNudoCorto.Nudo r s x z ↔ Mitades r m s x z := by
  have a := pareja p u (oferta p u g)
  have b := pareja u q (oferta u q h)
  have e : Enlace r s (14+14) (tritos r+tritos m) (Mitades r m s) :=
    compone a b (fun _ _ _ f k=>⟨_,f,k⟩)
  have l : tritos r+tritos m=CodexBNudoCorto.h r := by
    rw [v,CodexBNudoCorto.h,peso_final g,tritos]
    have := g.1;omega
  rw [l] at e
  exact agota (base (fija.correcta p q)) e (fun w=>junta c w)

theorem inserta (p : Padre r) (q : Padre s) (f : CodexBDoceIntermedios.fila a) (c : columna (s%9))
    (g : Envia r a) :
    CodexBNudoCorto.Nudo r s x z ↔ Mitades r (intermedio a (s%9)) s x z := by
  obtain ⟨u,b,h,w,e⟩ := datos f c
  exact iguales p q u (by rw [b];exact g) h w e

theorem unica (p : Padre r) (q : Padre s) (f : CodexBDoceIntermedios.fila a) (c : columna (s%9))
    (g : Envia r a) (n : CodexBNudoCorto.Nudo r s x z) :
    ∃! y, Cita r (intermedio a (s%9)) 14 x y ∧ Cita (intermedio a (s%9)) s 14 y z := by
  obtain ⟨y,h,k⟩ := (inserta p q f c g).mp n
  refine ⟨y,⟨h,k⟩,fun w v=>?_⟩
  have l := v.1.2.2.symm.trans h.2.2
  rw [V,V] at l;omega

end CodexBDosPorCatorce
#print axioms CodexBDosPorCatorce.junta
#print axioms CodexBDosPorCatorce.iguales
#print axioms CodexBDosPorCatorce.inserta
#print axioms CodexBDosPorCatorce.unica
