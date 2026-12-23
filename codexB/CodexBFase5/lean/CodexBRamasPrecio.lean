import CodexBUmbralArbol

/- Codex B · Los dos mínimos de una fusión se pueden leer en árboles
   finitos del centro. La raíz y los cortes interiores usan la misma regla. -/
namespace CodexBRamasPrecio
open Salidas Reinicios CodexBArbolCima CodexBPrimerExceso CodexBPesoArbol
open CodexBPodaRecord CodexBPrecioTecho CodexBUmbralArbol
variable {b K t i j k x y p u B : ℕ}

structure Corte (b K t k p B : ℕ) : Prop where
  g : Grande b K t
  e : Entrada b k p
  f : F K t k p=B+1

theorem Corte.bajo (c : Corte b K t k p B) : B≤b+3^K*t := by
  have u := tope (fin (c.g.levanta c.e))
  rw [c.f] at u
  omega

theorem Corte.cabe (c : Corte b K t k p B) (h : Entrada b i x) (l : j< i) :
    iterar j (F K t i x)≤B ↔ Mejora p k (iterar j x) (i-j) := by
  have a := original h
  have z : Llega b (i-j) (iterar j x) := cola (by rwa [Nat.add_sub_of_le l.le])
  rw [←c.g.orden (original c.e) z,←c.g.sufijo a l.le,c.f]
  omega

theorem Corte.sube (c : Corte b K t k p B) (r : Rama b k p i x) :
    0<F K t i x ∧ F K t i x≤B ∧ Sale B (F K t i x) (b+3^K*t+1) := by
  have v := c.g.levanta r.1
  have j : ∀ d< i, iterar d (F K t i x)≤B :=
    fun d m=>(c.cabe r.1 m).mpr (r.2.2 _ m)
  have g := c.bajo
  exact ⟨pos (fin v),j 0 r.2.1,desde j (by rw [v.1];exact .fuera (by omega))⟩

theorem Corte.baja (c : Corte b K t k p B) (q : u≤B) (w : Sale B u (b+3^K*t+1)) :
    ∃ i x, Rama b k p i x ∧ u=F K t i x := by
  obtain ⟨i,d,h⟩ := hasta w
  have v : Llega (b+3^K*t) i u := ⟨d,fun j l=>(h j l).trans c.bajo⟩
  obtain ⟨x,f,rfl⟩ := c.g.baja v
  refine ⟨i,x,⟨f,?_,fun j l=>(c.cabe f l).mp (h j l)⟩,rfl⟩
  by_contra! g
  have w0 : i=0 := by omega
  subst i
  rw [iterar] at d
  have := c.bajo
  omega

theorem Corte.lider (c : Corte b K t k p B) (v : Cabeza b k p i x) :
    Lider B (b+3^K*t+1) (F K t i x) := by
  obtain ⟨a,l,h⟩ := c.sube v.1
  refine ⟨a,l,h,?_⟩
  intro y _ m r
  obtain ⟨j,z,u,rfl⟩ := c.baja (m.le.trans l) r
  exact v.2 j z u ((c.g.orden (original v.1.1) (original u.1)).mp m)

theorem Corte.cabeza (c : Corte b K t k p B) (w : Lider B (b+3^K*t+1) u) :
    ∃ i x, Cabeza b k p i x ∧ u=F K t i x := by
  obtain ⟨i,x,a,rfl⟩ := c.baja w.2.1 w.2.2.1
  refine ⟨i,x,⟨a,?_⟩,rfl⟩
  intro j y d m
  obtain ⟨q,_,r⟩ := c.sube d
  exact w.2.2.2 _ q ((c.g.orden (original a.1) (original d.1)).mpr m) r

theorem Corte.existe (c : Corte b K t k p B) (a : 0<u) (l : u≤B)
    (h : Sale B u (b+3^K*t+1)) : ∃ i x, Cabeza b k p i x := by
  obtain ⟨y,v,_⟩ := CodexBPrimerExceso.lider a l h
  obtain ⟨i,x,e,_⟩ := c.cabeza v
  exact ⟨i,x,e⟩

end CodexBRamasPrecio

#print axioms CodexBRamasPrecio.Corte.sube
#print axioms CodexBRamasPrecio.Corte.baja
#print axioms CodexBRamasPrecio.Corte.lider
#print axioms CodexBRamasPrecio.Corte.cabeza
#print axioms CodexBRamasPrecio.Corte.existe
