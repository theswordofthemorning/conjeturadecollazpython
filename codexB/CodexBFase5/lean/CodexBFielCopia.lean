import CodexBOrdenV

/- Codex B · Caracterización intrínseca de los árboles ordenados
   que aparecen a alturas arbitrarias con las mismas aristas y restos. -/
namespace CodexBFielCopia
open Salidas Reinicios CodexBOrdenV CodexBPrecioTecho CodexBPesoArbol
open CodexBArbolCima CodexBCopia CodexBTraslado CodexBPrimerExceso
variable {b c W K x y i j t : ℕ} {f : ℕ → ℕ}

theorem respeta (q : Copia b c f) (r : Llega b i x) :
    Llega c i (f x) ∧ peso i (f x)=peso i x := by
  induction i generalizing x with
  | zero =>
    have e : x=b+1 := r.1
    exact ⟨⟨by rw [iterar,e,q.raiz],by simp⟩,rfl⟩
  | succ i ih =>
    have p := fin r
    have u := r.2 0 (by omega)
    change x≤b at u
    obtain ⟨g,h⟩ := ih (fin_mas r)
    rw [CodexBProyectaArbol.parte,peso,peso,q.dos p,←q.paso p u,h]
    exact ⟨⟨(q.interior p).mpr u,g⟩,rfl⟩

theorem vuelve (q : Copia b c f) (l : 3^(b+1)≤c+1) : Fiel b := by
  intro x y i j a d w h
  obtain ⟨u,r⟩ := respeta q a
  obtain ⟨v,t⟩ := respeta q d
  have g := CodexBBrechaEntera.orden (by omega) l
    (Nat.le_succ_of_le (profundidad a)) (Nat.le_succ_of_le (profundidad d))
    u.1 v.1 ((q.orden (fin a) (fin d)).mpr w)
  rw [r,t] at g
  unfold Mejora at h
  omega

open Classical in
noncomputable def dia (b x : ℕ) := if h : ∃ i, Llega b i x then Nat.find h else 0

noncomputable def F (b K t x : ℕ) := x+paso K (dia b x) x*t

theorem vale (r : Llega b i x) (K t : ℕ) : F b K t x=x+paso K i x*t := by
  classical
  have a : ∃ i, Llega b i x := ⟨i,r⟩
  rw [F,dia,dite_eq_left a,una (Nat.find_spec a) r]

theorem creciente (p : Fiel b) (a : Acota b W) (l : W<K) (t : ℕ)
    (u : Zona b x) (v : Zona b y) (h : x≤y) :
    F b K t x≤F b K t y ∧ (x<y → F b K t x<F b K t y) := by
  obtain ⟨i,e⟩ := hasta u
  obtain ⟨j,d⟩ := hasta v
  have m := p e d h
  rw [CodexBOrdenPoda.precio ((a e).trans l.le) ((a d).trans l.le)] at m
  have g := Nat.mul_le_mul_right t
    (show paso K i x≤paso K j y from le_of_not_gt (fun r=>m (.inl r)))
  rw [vale e,vale d]
  omega

theorem replica (p : Fiel b) (a : Acota b W) (l : W<K) (e : 2∣t) :
    Copia b (b+3^K*t) (F b K t) := by
  constructor
  · rw [vale (show Llega b 0 (b+1) from ⟨rfl,by simp⟩)]
    simp [CodexBTraslado.paso,peso,add_right_comm]
  · intro x u
    obtain ⟨i,g⟩ := hasta u
    rw [vale g]
    exact fin (CodexBPoda.criterio g ((a g).trans l.le) (conserva p g) _)
  · intro y v
    obtain ⟨i,h⟩ := hasta v
    obtain ⟨x,g,r,_⟩ := CodexBProyectaArbol.proyecta a l h
    exact ⟨x,fin g,by rw [vale g,r]⟩
  · intro x y u v
    exact ⟨fun r=>le_of_not_gt (fun m=>r.not_gt ((creciente p a l _ v u m.le).2 m)),
      fun r=>(creciente p a l _ u v r).1⟩
  · intro x u
    obtain ⟨i,g⟩ := hasta u
    obtain ⟨z,rfl⟩ := e
    rw [vale g,mul_comm 2,←mul_assoc,Nat.add_mul_mod_self_right]
  · intro x u
    obtain ⟨i,g⟩ := hasta u
    have s := a g
    obtain ⟨d,w⟩ := Nat.exists_eq_succ_of_ne_zero (show K-peso i x≠0 by omega)
    rw [vale g,CodexBTraslado.paso,w,pow_succ,←mul_assoc,mul_right_comm _ 3 t,
      Nat.add_mul_mod_self_right]
  intro x u w
  obtain ⟨i,g⟩ := hasta u
  cases i with
  | zero => have f : x=b+1 := g.1;omega
  | succ i => rw [vale g,vale (fin_mas g),un_paso ((a g).trans l.le)]

theorem equivalencia (b : ℕ) :
    Fiel b ↔ ∀ B, ∃ c≥B, ∃ f, Copia b c f := by
  constructor
  · intro p B
    have h : 2*B≤3^(b+1)*(2*B) := Nat.le_mul_of_pos_left _ (by positivity)
    exact ⟨b+3^(b+1)*(2*B),by omega,_,replica p (universal b)
      (Nat.lt_succ_self b) (dvd_mul_right 2 B)⟩
  intro h
  obtain ⟨_,q,_,t⟩ := h (3^(b+1))
  exact vuelve t (Nat.le_succ_of_le q)

end CodexBFielCopia

#print axioms CodexBFielCopia.respeta
#print axioms CodexBFielCopia.vuelve
#print axioms CodexBFielCopia.replica
#print axioms CodexBFielCopia.equivalencia
