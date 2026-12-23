import CodexBCabezaRecord

/- Codex B · Criba ejecutable. Cada x≤N mira una sola V eventual.
   Si el reloj cruza su umbral, la fecha y la altura tienen cota.
   El rechazo es definitivo para ese mismo x. -/
namespace CodexBCribaPrecio
open Salidas Reinicios CodexBCabezaRecord CodexBRecordFinito CodexBRecordPrecio
open CodexBUmbralArbol CodexBListaRamas CodexBPrecioTecho CodexBPermanentePrecio
open CodexBFranja CodexBVertice
variable {x N j b k r : ℕ}

theorem corrido (p : 0<x) (l : x≤N) (h : Cruce x N j) (v : N≤r^5) :
    j< iterar j x ∧ iterar j x<3*N*r := by
  obtain ⟨u,a⟩ := limites p l h rfl
  have e := CodexBPesoArbol.profundidad
    (llega p (estricto h l) (b:=iterar j x-1) (by omega))
  have m : 0<N := by omega
  refine ⟨by omega,?_⟩
  by_contra! f
  have t := a.trans_lt (show 12*(3*N)^6<64*(3*N*r)^5 by
    calc
      _ = 36*((3*N)^5*N) := by ring
      _ < 64*((3*N)^5*N) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ ≤ 64*((3*N)^5*r^5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v)
      _ = _ := by rw [←mul_pow])
  exact t.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f _))

theorem prueba (b j x : ℕ) :
    (Rama b 0 (b+1) j x ∧ ∀ t∈lista b 0 (b+1), ¬Mejora x j t.2 t.1) ↔
      CodexBLecturaCima.Izquierda b j x := by
  constructor
  · exact fun h=>⟨h.1,fun i y r=>h.2 (i,y) (mem_lista.mpr r)⟩
  exact fun h=>⟨h.1,fun ⟨i,y⟩ w=>h.2 i y (mem_lista.mp w)⟩

instance dirige (x j : ℕ) : Decidable (Dirige x j) := decidable_of_iff _ (prueba _ _ _)

instance cruce (x N j : ℕ) : Decidable (Cruce x N j) := by
  unfold Cruce
  infer_instance

def Test (N x : ℕ) :=
  0<x ∧ x≤N ∧ ∃ j<3*N*N, Cruce x N j ∧ Dirige x j

instance test (N x : ℕ) : Decidable (Test N x) := by unfold Test;infer_instance

theorem correcto : Test N x ↔ Acepta N x := by
  constructor
  · exact fun ⟨p,q,j,_,h,r⟩=>⟨p,q,j,h,r⟩
  rintro ⟨p,l,j,h,r⟩
  obtain ⟨a,w⟩ := corrido p l h (Nat.le_self_pow (by decide) N)
  exact ⟨p,l,j,a.trans w,h,r⟩

instance acepta (N x : ℕ) : Decidable (Acepta N x) := decidable_of_iff _ correcto

def lista (N : ℕ) := (List.range (N+1)).filter (fun x=>decide (Acepta N x))

theorem mem : x∈lista N ↔ Acepta N x := by
  simp only [lista,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h=>⟨Nat.lt_succ_of_le h.2.1,h⟩⟩

theorem sale (h : x≤N) (q : x∉lista N) : ∀ M≥N, x∉lista M :=
  fun _ l t=>q (mem.mpr (decrece (mem.mp t) h l))

theorem criterio : Permanente x ↔ ∀ N, x≤N → x∈lista N :=
  ⟨fun h _ l=>mem.mpr (siempre h l),fun h=>perpetua (fun _ l=>mem.mp (h _ l))⟩

theorem banda (h : 4≤k) (q : x∈lista (2^k)) :
    ∃ j<3^k, Cruce x (2^k) j ∧ 2^k< iterar j x ∧ iterar j x<3^k ∧
      EsV (2*iterar j x) ∧ Precio (iterar j x) x := by
  obtain ⟨p,l,j,v,r⟩ := mem.mp q
  obtain ⟨a,b⟩ := franja p l v h
  have g := (corrido p l v (Nat.le_self_pow (by decide) _)).1
  have := CodexBReencuentroV.marca p (estricto v l)
  exact ⟨j,g.trans b,v,a,b,by unfold EsV;omega,j,r⟩

end CodexBCribaPrecio

#print axioms CodexBCribaPrecio.corrido
#print axioms CodexBCribaPrecio.correcto
#print axioms CodexBCribaPrecio.sale
#print axioms CodexBCribaPrecio.criterio
#print axioms CodexBCribaPrecio.banda

