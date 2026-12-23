import CodexBDosSalidasDeOnce

/- Codex B · Entre los padres de peso once se puede leer en el
   patrón si el padre es emisor. Los descartes sin entrada de un
   no emisor ocupan una sola clase binaria módulo 32. -/
namespace CodexBEmisorObligado
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBTextoDeUves CodexBSeparaLosTrece
open CodexBCuatroDescartes CodexBDosSalidasDeOnce CodexBPatronPropio
open CodexBCortesPorPadre CodexBSeisSalidas
open CodexBNudoDeV (En dentro)
open CodexBCuentaCatorce (emite)
open CodexBRecuperaLaEntrada (inversa)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s t u x y z i j d : ℕ}

theorem activo (p : Padre r) (l : peso 16 r=11) : Activo r := by
  have a := datos p
  exact ⟨fun h=>by have := a.2.2.2.1 h;omega,fun h=>by have := (a.2.2.2.2 h).1;omega⟩

theorem camino (p : En r x) (l : peso 16 r=11) (w : ¬especial r) (a : Abierto x) :
    Camino x := by
  have h := activo p.1 l
  rcases (CodexBCausasDeDescarte.normal (x:=x) (by rw [p.2];exact h.1)).mp a.2 with
    g|⟨b,z,t,u,v,k,c⟩|g
  · exact (a.1 g).elim
  · have f := c.1.2.symm.trans p.2
    subst u
    exact (w (necesario k c a.1 h.2).1).elim
  exact g

theorem unica (p : En r x) (l : peso 16 r=11) (w : ¬emite r) (a : Abierto x) :
    iterar 16 x%32=31 := by
  have imposible {m s y : ℕ} (c : CodexBDosExcepciones.Cita m s 14 x y) : False := by
    have f := c.1.2.symm.trans p.2
    subst m
    exact w (CodexBTransportaCatorce.emisor c)
  rcases (CodexBCausasDeDescarte.normal (x:=x)
    (by rw [p.2];exact (activo p.1 l).1)).mp a.2 with
    g|⟨_,_,_,_,_,_,c⟩|⟨b,L,m,_,_,t,v,s,z,_,g,_⟩
  · exact (a.1 g).elim
  · exact (imposible c).elim
  cases L with
  | nil => rw [lee] at m;subst b;exact puerta g
  | cons f L =>
    obtain ⟨k,c,_⟩ : ∃ k, enlace f x k ∧ lee L k b := m
    cases f with
    | una r s => exact (imposible c).elim
    | dos r s => exact puerta c

theorem obliga (p : Padre r) (q : Padre s) (l : peso 16 r=11) (v : peso 16 s=11)
    (h : Identicos r s d) (e : emite r) : emite s := by
  by_contra w
  obtain ⟨i,j,a,b,k⟩ := CodexBDosSalidasDeOnce.dos p l e
  have m := unica (dentro q _) v w ((pasa p q h).mp a)
  have n := unica (dentro q _) v w ((pasa p q h).mp b)
  have f (z t : ℕ) (u : peso 16 z=11) :
      iterar 16 (P z t)=iterar 16 z+3^13*t := by
    rw [show 13=2+peso 16 z by omega];exact (CodexBResiduoTrazo.avanza _ 16 2 _).1
  rw [f _ _ v] at m n
  apply k
  rw [f _ _ l,f _ _ l]
  omega

theorem igual (p : Padre r) (q : Padre s) (l : peso 16 r=11) (v : peso 16 s=11)
    (h : Identicos r s d) : emite r ↔ emite s := by
  obtain ⟨_,a⟩ := inversa q h
  exact ⟨obliga p q l v h,obliga q p v l a⟩

end CodexBEmisorObligado
#print axioms CodexBEmisorObligado.camino
#print axioms CodexBEmisorObligado.unica
#print axioms CodexBEmisorObligado.igual
