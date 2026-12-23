import CodexBUmbralPrecio

/- Codex B · Un solo líder por precio y fecha en cada V.
   Las llegadas de puros impares de un líder físico aseguran
   la coincidencia de los dos nombres. -/
namespace CodexBUnaPrecio
open Salidas Reinicios CodexBCabezaRecord CodexBPrefijosPrecio CodexBRecordPrecio
open CodexBPrecioTecho CodexBArbolCima CodexBUmbralArbol CodexBPrimerExceso
open CodexBFranja CodexBFila
variable {x y i j b P : ℕ}

theorem unica (p : Dirige x i) (q : Dirige y j) (e : iterar i x=iterar j y) :
    x=y ∧ i=j := by
  have f : ¬Mejora x i y j := p.2 _ _ (by rw [e];exact q.1)
  have t : ¬Mejora y j x i := q.2 _ _ (by rw [←e];exact p.1)
  have w : x=y := by unfold Mejora at f t;omega
  subst y
  exact ⟨rfl,CodexBPesoArbol.una (sitio_primero p e) (sitio_primero q rfl)⟩

theorem directo (p : 0<x) (r : Record x j) (h : ¬Pierde x j) :
    Dirige x j := by
  have v := BasesPadres.positivo j _ p
  refine ⟨entrada p r (by omega),?_⟩
  intro i z w g
  exact h ⟨z,i,w.1.1,by have := w.1.2.1;omega,g⟩

theorem precio (p : Fisico P x) (r : Record x j) (h : iterar j x=P)
    (m : 2^j*P<3^peso j x*(x+1)) : Dirige x j := by
  have u := BasesPadres.positivo j _ p.1
  refine ⟨entrada p.1 r (by omega),?_⟩
  intro i y w g
  have e : iterar i y=P := by have := w.1.2.1;omega
  have t := original w.1
  have a : x≤y := by
    have q := fin t
    unfold Zona at q
    rw [h,Nat.sub_add_cancel (by omega : 1≤P)] at q
    exact le_of_not_gt (fun f=>p.2.2.2 _ w.1.1 f q)
  have d : 2^i*3^peso j x≤2^j*3^peso i y := by unfold Mejora at g;omega
  have l : y<x+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i*3^peso j x)
    have v := BasesPadres.cota i y
    rw [e] at v
    calc
      _ ≤ 2^j*3^peso i y*y := Nat.mul_le_mul_right _ d
      _ = 2^j*(3^peso i y*y) := by ring
      _ ≤ 2^j*(2^i*P) := Nat.mul_le_mul_left _ v
      _ = 2^i*(2^j*P) := by ring
      _ < 2^i*(3^peso j x*(x+1)) := Nat.mul_lt_mul_of_pos_left m (by positivity)
      _ = _ := by ring
  have z : y=x := by omega
  subst y
  have f := CodexBPesoArbol.una t (llega p.1 r (by omega))
  subst i
  unfold Mejora at g
  omega

theorem impares (p : Fisico P x) (h : iterar j x=P) (u : 0<j) (w : peso j x=j)
    (e : 2^j*(P+1)=3^j*(x+1)) : Dirige x j := by
  apply precio p (CodexBTestigoPrecio.maximo w u) h
  rw [w,←e]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

end CodexBUnaPrecio

#print axioms CodexBUnaPrecio.unica
#print axioms CodexBUnaPrecio.directo
#print axioms CodexBUnaPrecio.precio
#print axioms CodexBUnaPrecio.impares

