import CodexBCancelacion17

/- Codex B · Operaciones con dos prefijos del mismo ascenso.
   La fecha del vértice en el ascenso ordena sus valores. -/
namespace CodexBPrefijo31483
open CodexBPrueba31483 CodexBDosRectas17 CodexBRedDePlazo
open CodexBSegmento31483 CodexBRedesEn31483
variable {i j k n m r s v w : ℕ}

theorem determinado (p : tramo i n v) (q : tramo i n w) : v=w :=
  CodexBCuentaDeVueltas.unico CodexBCancelacion17.datosA
    (CodexBCancelacion17.misma.mp p) (CodexBCancelacion17.misma.mp q)

theorem concatena (p : tramo i n v) (q : tramo j v w) : tramo (i+j) n w := by
  induction p with
  | cero => rwa [zero_add]
  | @mas t k v _ ih =>
    rw [show k+1+j=k+j+1 by omega]
    exact .mas t (ih q)

theorem corta (p : tramo k n m) (l : i≤k) :
    ∃ v, tramo i n v ∧ tramo (k-i) v m := by
  induction i generalizing k n with
  | zero => exact ⟨n,.cero _,by simpa only [Nat.sub_zero] using p⟩
  | succ i ih =>
    cases p with
    | cero => omega
    | @mas t k m g =>
      obtain ⟨v,h,q⟩ := ih g (by omega)
      exact ⟨v,.mas t h,by rwa [show k+1-(i+1)=k-i by omega]⟩

theorem despues (p : tramo i n v) (q : tramo j n w) (l : i≤j) : tramo (j-i) v w := by
  obtain ⟨u,h,g⟩ := corta q l
  rwa [determinado h p] at g

theorem ultimo (p : tramo (i+1) n w) :
    ∃ t, tramo i n (39158+131072*t) ∧ w=52923+177147*t := by
  obtain ⟨v,h,q⟩ := corta p (Nat.le_succ i)
  rw [show i+1-i=1 by omega] at q
  cases q with
  | mas t g =>
    cases g
    exact ⟨t,h,rfl⟩

theorem agrega (p : tramo i n v) (q : tramo k n m) (l : i<k) :
    ∃ w, tramo (i+1) n w ∧ A w=G v := by
  obtain ⟨w,h,_⟩ := corta q (show i+1≤k by omega)
  obtain ⟨t,a,b⟩ := ultimo h
  exact ⟨w,h,by rw [determinado p a,b,AA]⟩

theorem anterior (p : tramo (i+1) n w) :
    w ≡ 52923 [MOD 177147] ∧ ∃ v, tramo i n v ∧ G v=A w := by
  obtain ⟨t,a,e⟩ := ultimo p
  rw [e]
  exact ⟨Nat.add_mul_mod_self_left _ _ _,_,a,AA _⟩

theorem etiqueta (p : tramo i n v) (l : n ≡ 0 [MOD 177147]) : borde v := by
  cases i with
  | zero => cases p;exact .inl l
  | succ i => exact .inr (anterior p).1

theorem mayor (p : tramo k n m) : A n≤A m ∧ (0<k → A n<A m) := by
  induction p with
  | cero => exact ⟨le_rfl,by omega⟩
  | mas t _ ih =>
    have e := (alto (39158+131072*t)).1
    rw [AA] at e
    have h := e.trans_le ih.1
    exact ⟨h.le,fun _=>h⟩

theorem orden (p : tramo i n v) (q : tramo j n w) : A v≤A w ↔ i≤j := by
  constructor
  · intro a
    by_contra! h
    exact a.not_gt ((mayor (despues q p h.le)).2 (by omega))
  exact fun h=>(mayor (despues p q h)).1

theorem contigua (p : tramo i n v) (q : tramo (i+1) n w) : G v=A w := by
  obtain ⟨u,g,e⟩ := agrega p q (by omega)
  rw [←e,determinado g q]

end CodexBPrefijo31483
#print axioms CodexBPrefijo31483.corta
#print axioms CodexBPrefijo31483.despues
#print axioms CodexBPrefijo31483.orden
#print axioms CodexBPrefijo31483.contigua
