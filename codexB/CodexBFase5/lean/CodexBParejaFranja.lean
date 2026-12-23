import CodexBPrecioEnCima

/- Codex B · Cada par fijo de nombres se estabiliza, aunque las
   cimas que atestiguan ese par sigan cambiando con la franja. -/
namespace CodexBParejaFranja
open Salidas CodexBPrimerExceso CodexBFranja CodexBEntrada CodexBRecordPrecio
open CodexBPermanentePrecio CodexBMarcasComunes CodexBIdentidad IgualdadIdentitaria
open CodexBPrecioTecho CodexBUmbralArbol CodexBArbolCima
variable {P b m v k x j : ℕ}

def Par (m v : ℕ) := Raices.Minimo m ∧ Permanente v ∧ Identicos m v
def SeVe (k m v : ℕ) := ∃ P, Franja k P ∧ Fisico P m ∧ Precio P v

theorem cabeza (h : Permanente v) (r : Record v j) :
    Precio (iterar j v) v := by
  have p := BasesPadres.positivo j v h.1
  refine ⟨j,(rama_raiz _ _ _).mpr ⟨⟨h.1,by omega,.inr r⟩,r.1⟩,?_⟩
  intro i z w g
  exact h.2 j ⟨z,i,w.1.1,by have := w.1.2.1;omega,g⟩

theorem persistente (p : ∀ B, ∃ k≥B, ∃ P, Franja k P ∧ Precio P v) : Permanente v := by
  obtain ⟨_,_,_,_,i,f⟩ := p 0
  refine ⟨f.1.1.1,?_⟩
  rintro j ⟨z,d,q,e,u⟩
  obtain ⟨k,r,P,w,n,a⟩ := p (CodexBPrecioEnCima.limite v d j)
  have b := CodexBPrecioEnCima.acota a q e u
  have t := (r.trans_lt Nat.lt_two_pow_self).trans_le w.1
  omega

theorem identificados (q : Fisico P m) (s : Precio P v) : Identicos m v := by
  obtain ⟨j,a,_⟩ := hasta q.2.2.1
  obtain ⟨i,w⟩ := s
  have h := w.1.1.2.1
  have u := q.2.1
  have r := q.1
  exact (shortcut _ _).mpr ⟨j,i,by omega⟩

theorem retorna (a : ∀ B, ∃ k≥B, SeVe k m v) : Par m v := by
  have f : CodexBPermanencia.Permanece m := CodexBEstableFranja.muchas (by
    intro B
    obtain ⟨k,t,P,h,l,_⟩ := a B
    exact ⟨k,t,P,h,l⟩)
  have g : Permanente v := persistente (by
    intro B
    obtain ⟨k,t,P,h,_,r⟩ := a B
    exact ⟨k,t,P,h,r⟩)
  obtain ⟨_,_,_,_,h,d⟩ := a 0
  exact ⟨CodexBPermanencia.minimo f,g,identificados h d⟩

theorem salida (a : Par m v) :
    ∃ B, ∀ j, Cima v j → B < iterar j v → Fisico (iterar j v) m := by
  obtain ⟨q,g,e⟩ := a
  obtain ⟨u,d,t⟩ := (shortcut _ _).mp e
  have f := CodexBPermanencia.persiste q (fuga.mp (fun r=>
    (fuga.mpr (escapa g)) ((CodexBEntrada.clase e).mp r)))
  refine ⟨2^u*m+2^d*v,?_⟩
  intro j w h
  let b := iterar j v-1
  have p : iterar j v=b+1 := by unfold b;omega
  have z := despues t (b:=b) (by omega) (by omega) (fin (llega g.1 w.1 p))
  have r := Nat.le_mul_of_pos_left m (show 0<2^u by positivity)
  have y := CodexBMarcasPrecio.manda (f b (by omega)) z
  exact (show b+1=iterar j v from p.symm) ▸ y

theorem todas (a : Par m v) : ∃ n, ∀ k≥n, SeVe k m v := by
  obtain ⟨B,u⟩ := salida a
  obtain ⟨n,g⟩ := CodexBFranjaRecord.marcas a.2.1.1 (fuga.mpr (escapa a.2.1))
  refine ⟨n+B,?_⟩
  intro k l
  obtain ⟨j,r,w⟩ := g k (by omega)
  exact ⟨_,w,u j r (((show B≤k by omega).trans_lt Nat.lt_two_pow_self).trans_le w.1),
    cabeza a.2.1 r.1⟩

theorem estable (m v : ℕ) : ∃ n, ∀ k≥n, SeVe k m v ↔ Par m v := by
  by_cases a : Par m v
  · obtain ⟨n,g⟩ := todas a
    exact ⟨n,fun _ l=>⟨fun _=>a,fun _=>g _ l⟩⟩
  have h := mt (retorna (m:=m) (v:=v)) a
  push Not at h
  obtain ⟨n,t⟩ := h
  exact ⟨n,fun k l=>iff_of_false (t k l) a⟩

end CodexBParejaFranja

#print axioms CodexBParejaFranja.cabeza
#print axioms CodexBParejaFranja.persistente
#print axioms CodexBParejaFranja.retorna
#print axioms CodexBParejaFranja.todas
#print axioms CodexBParejaFranja.estable
