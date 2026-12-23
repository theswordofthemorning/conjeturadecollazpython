import CodexBProyectaArbol

/- Codex B · Quedan las entradas cuyo precio de avance hasta
   la cima es mayor que uno en cada sufijo no vacío. -/
namespace CodexBPoda
open Salidas Reinicios CodexBArbolCima CodexBTraslado CodexBPesoArbol
open CodexBProyectaArbol
variable {b i j x u v r s t W K : ℕ}

def Ligera : ℕ → ℕ → Prop
  | 0,_ => True
  | i+1,x => 2^(i+1)≤3^peso (i+1) x ∧ Ligera i (T x)

theorem criterio (e : Llega b i x) (l : peso i x≤K)
    (f : Ligera i x) (t : ℕ) :
    Llega (b+3^K*t) i (x+paso K i x*t) := by
  induction i generalizing x with
  | zero =>
    have p : x=b+1 := e.1
    exact ⟨by simp [iterar,p,CodexBTraslado.paso,peso,add_right_comm],by simp⟩
  | succ i ih =>
    rw [parte,un_paso l]
    rw [Ligera] at f
    have q : paso K (i+1) x≤3^K := calc
      _ ≤ 3^peso (i+1) x*3^(K-peso (i+1) x) := Nat.mul_le_mul_right _ f.1
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le l]
    exact ⟨Nat.add_le_add ((parte _ _ _).mp e).1 (Nat.mul_le_mul_right t q),
      ih (fin_mas e) (by rw [peso] at l;omega) f.2⟩

theorem retro (e : x≤b) (g : x+s*t≤b+r*t) (m : u≤t) : x+s*u≤b+r*u := by
  rcases le_total s r with h|h
  · exact Nat.add_le_add e (Nat.mul_le_mul_right _ h)
  obtain ⟨k,q⟩ := Nat.exists_eq_add_of_le m
  rw [q,mul_add,mul_add] at g
  have := Nat.mul_le_mul_right k h
  omega

theorem anida (e : Llega b i x) (l : peso i x≤K)
    (g : Llega (b+3^K*t) i (x+paso K i x*t)) (m : u≤t) :
    Llega (b+3^K*u) i (x+paso K i x*u) := by
  induction i generalizing x with
  | zero => exact criterio e l trivial u
  | succ i ih =>
    rw [parte,un_paso l] at g ⊢
    exact ⟨retro ((parte _ _ _).mp e).1 g.1 m,
      ih (fin_mas e) (by rw [peso] at l;omega) g.2⟩

theorem necesario (w : peso i x≤W) (h : W≤K) (p : b<3^(K-W)*t)
    (g : x+paso K i x*t≤b+3^K*t) : 2^i≤3^peso i x := by
  by_contra! l
  have j : 3^K+3^(K-W)≤paso K i x := calc
    _ ≤ 3^peso i x*3^(K-peso i x)+3^(K-peso i x) := by
      rw [←pow_add,Nat.add_sub_of_le (w.trans h)]
      exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _
    _ = (3^peso i x+1)*3^(K-peso i x) := by rw [add_mul,one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ l
  have a := Nat.mul_le_mul_right t j
  rw [add_mul] at a
  omega

theorem exacta (e : Llega b i x) (w : peso i x≤W) (h : W≤K) (p : b<3^(K-W)*t) :
    Llega (b+3^K*t) i (x+paso K i x*t) ↔ Ligera i x := by
  refine ⟨fun g=>?_,fun f=>criterio e (w.trans h) f t⟩
  induction i generalizing x with
  | zero => trivial
  | succ i ih =>
    rw [parte,un_paso (w.trans h)] at g
    exact ⟨necesario w h p g.1,ih (fin_mas e) (by rw [peso] at w;omega) g.2⟩

theorem definitivo (a : Acota b W) (h : W<K) (p : b<3^(K-W)*t) :
    Llega (b+3^K*t) i u ↔ ∃ x, Llega b i x ∧ Ligera i x ∧ u=x+paso K i x*t := by
  refine ⟨fun g=>?_,?_⟩
  · obtain ⟨x,e,v,_⟩ := proyecta a h g
    exact ⟨x,e,(exacta e (a e) h.le p).mp (v ▸ g),v⟩
  rintro ⟨x,e,f,rfl⟩
  exact criterio e ((a e).trans h.le) f t

end CodexBPoda

#print axioms CodexBPoda.criterio
#print axioms CodexBPoda.anida
#print axioms CodexBPoda.exacta
#print axioms CodexBPoda.definitivo
