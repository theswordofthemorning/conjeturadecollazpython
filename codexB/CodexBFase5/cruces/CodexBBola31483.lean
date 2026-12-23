import CodexBPrefijo31483

/- Codex B · Se inspeccionan todos los vecinos, también las visitas
   que saltan en una sola operación por la red antigua completa. -/
namespace CodexBBola31483
open CodexBPrueba31483 CodexBDosRectas17 CodexBRedDePlazo
open CodexBSegmento31483 CodexBRedesEn31483 CodexBPasoEn31483 CodexBPrefijo31483
variable {i j k n m r s v w x y : ℕ}

inductive radio (x : ℕ) : ℕ → ℕ → Prop where
 | inicial : radio x 0 x
 | avanza {i u v : ℕ} : radio x i u → paso u v → radio x (i+1) v

def bola (x r y : ℕ) := ∃ i≤r, radio x i y

theorem recorre (p : tramo i n v) : radio (A n) i (A v) := by
  induction i generalizing v with
  | zero => cases p;exact .inicial
  | succ i ih =>
    obtain ⟨t,h,rfl⟩ := ultimo p
    exact .avanza (ih h) (.inl (sube t))

theorem interior (p : tramo k n m) (l : n ≡ 0 [MOD 177147])
    (q : radio (A n) i y) (d : i≤k) :
    ∃ j ≤ i, ∃ v, tramo j n v ∧ y=A v := by
  induction q with
  | inicial => exact ⟨0,le_rfl,n,.cero _,rfl⟩
  | @avanza i u y _ e ih =>
    obtain ⟨j,b,v,a,rfl⟩ := ih (by omega)
    rcases vecinos (etiqueta a l) e with h|h|⟨t,f,g,c⟩
    · exact ⟨j,by omega,v,a,h⟩
    · obtain ⟨w,q,z⟩ := agrega a p (by omega)
      exact ⟨j+1,by omega,w,q,h.trans z.symm⟩
    cases j with
    | zero => cases a;unfold Nat.ModEq at l t;omega
    | succ j =>
      obtain ⟨w,h,z⟩ := (anterior a).2
      have eq : f=w := by rw [G] at z c;omega
      rw [eq] at g
      exact ⟨j,by omega,w,h,g⟩

theorem exacta (p : tramo k n m) (l : n ≡ 0 [MOD 177147]) (d : r≤k) :
    bola (A n) r y ↔ ∃ j≤r, ∃ v, tramo j n v ∧ y=A v := by
  constructor
  · rintro ⟨i,b,t⟩
    obtain ⟨j,h,v,w,g⟩ := interior p l t (b.trans d)
    exact ⟨j,h.trans b,v,w,g⟩
  rintro ⟨i,b,v,w,rfl⟩
  exact ⟨i,b,recorre w⟩

theorem no_menor (p : tramo k n m) (l : n ≡ 0 [MOD 177147])
    (h : bola (A n) k y) : A n≤y := by
  obtain ⟨_,_,_,q,rfl⟩ := (exacta p l le_rfl).mp h
  exact (mayor q).1

theorem sin_salto (a : tramo i n v) (b : tramo j n w) (l : n ≡ 0 [MOD 177147])
    (p : paso (A v) (A w)) : j ≤ i+1 := by
  by_contra! d
  obtain ⟨r,h,c⟩ := agrega a b (by omega)
  have g : A r<A w := lt_of_not_ge (fun e=>d.not_ge ((orden b h).mp e))
  have t : A v<A w := lt_of_not_ge (fun e=>by have := (orden b a).mp e;omega)
  rcases vecinos (etiqueta a l) p with q|q|⟨_,z,e,f⟩
  · exact t.ne' q
  · exact g.ne' (q.trans c.symm)
  have := (alto z).1
  omega

theorem arco (a : tramo i n v) (b : tramo j n w) (l : n ≡ 0 [MOD 177147]) :
    paso (A v) (A w) ↔ j ≤ i+1 ∧ i≤j+1 := by
  refine ⟨fun t=>⟨sin_salto a b l t,sin_salto b a l (simetria t)⟩,?_⟩
  have av {i v w : ℕ} (p : tramo i n v) (q : tramo (i+1) n w) : paso (A v) (A w) := by
    rw [←contigua p q]
    exact .inl (uneA (by rw [contigua p q];exact enA _))
  intro q
  rcases show j = i ∨ j = i+1 ∨ i=j+1 by omega with v|v|v
  · subst j
    rw [determinado a b]
    exact .inr (CodexBRedDeOmar.refl _)
  · subst j
    exact av a b
  subst i
  exact simetria (av b a)

end CodexBBola31483
#print axioms CodexBBola31483.exacta
#print axioms CodexBBola31483.no_menor
#print axioms CodexBBola31483.arco
