import CodexBBifurcacionInversa

/- Codex B · Lector en orden inverso. La longitud decide entre
   dos últimas piezas cuando las dos parecen posibles. -/
namespace CodexBRegresaPorUves
open Salidas Reinicios CodexBArranque CodexBPrevioDeV CodexBBifurcacionInversa
open CodexBDosExcepciones CodexBNudoCorto CodexBUltimoBrazo CodexBTextoDeUves
open CodexBLecturaUnica Pieza
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s m x y z w t v u : ℕ} {d e : Pieza} {L K : List Pieza}

def vuelve (L : List Pieza) (z x : ℕ) := lee L.reverse x z

theorem cabeza (d : Pieza) (L : List Pieza) (z x : ℕ) :
    vuelve (d::L) z x ↔ ∃ y, enlace d y z ∧ vuelve L y x := by
  rw [vuelve,List.reverse_cons,concatena]
  simp only [simple,vuelve,and_comm]

theorem al_reves (L : List Pieza) : largo L.reverse=largo L := by
  have uno (K : List Pieza) (d : Pieza) : largo (K++[d])=largo K+paso d := by
    induction K with
    | nil => simp [largo]
    | cons e K ih => simp only [List.cons_append,largo,ih,add_assoc]
  induction L with
  | nil => rfl
  | cons d L ih => rw [List.reverse_cons,uno,ih,largo,add_comm]

theorem corta (p : Cita r s 14 x z) (a : Cita t m 14 y z) : r=t ∧ s=m ∧ x=y := by
  have b : iterar 16 y=iterar 16 x := by
    rw [show 16=14+2 by decide,sumar,sumar,p.2.2,a.2.2]
  have f := CodexBNudoDeV.inyectiva p.1 a.1 b
  exact ⟨by rw [←p.1.2,←a.1.2,f],p.2.1.2.symm.trans a.2.1.2,f⟩

theorem distinta (p : Nudo r s x z) (g : entera (dos r s)) (a : Cita t m 14 y z)
    (h : vuelve L x v) (b : vuelve K y u) (q : 2+largo L=1+largo K) : False := by
  have f : m=s := a.2.1.2.symm.trans p.2.1.2
  subst m
  cases K with
  | nil => rw [largo] at q;omega
  | cons d K =>
    obtain ⟨w,l,_⟩ := (cabeza _ _ _ _).mp b
    obtain ⟨j,n⟩ := separa p g a l
    cases L with
    | nil => rw [largo,largo,j] at q;omega
    | cons e L =>
      obtain ⟨c,i,_⟩ := (cabeza _ _ _ _).mp h
      exact n ⟨e,c,i⟩

theorem ultima (p : entera d) (g : entera e) (a : enlace d x z) (c : enlace e y z)
    (h : vuelve L x v) (b : vuelve K y u) (q : paso d+largo L=paso e+largo K) :
    d=e ∧ x=y := by
  cases d with
  | una r s =>
    cases e with
    | una t m =>
      obtain ⟨rfl,rfl,rfl⟩ := corta a c
      exact ⟨rfl,rfl⟩
    | dos t m => exact (distinta c g a b h q.symm).elim
  | dos r s =>
    cases e with
    | una t m => exact (distinta a p c h b q).elim
    | dos t m =>
      rw [enlace] at a c
      obtain ⟨rfl,rfl⟩ := atras a c
      exact ⟨by rw [a.2.1.2.symm.trans c.2.1.2],rfl⟩

end CodexBRegresaPorUves
#print axioms CodexBRegresaPorUves.corta
#print axioms CodexBRegresaPorUves.distinta
#print axioms CodexBRegresaPorUves.ultima
