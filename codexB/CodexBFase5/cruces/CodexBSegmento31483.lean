import CodexBPasoEn31483

/- Codex B · Un número arbitrario de repeticiones seguido de
   una parada. Se conserva la prueba de que el tramo es cerrado
   incluso después de añadir todos los enlaces de la red anterior. -/
namespace CodexBSegmento31483
open CodexBPrueba31483 CodexBDosRectas17 CodexBRedDePlazo
open CodexBRedesEn31483 CodexBPasoEn31483
variable {i k t n m v w x y z : ℕ}

inductive tramo : ℕ → ℕ → ℕ → Prop where
  | cero (n : ℕ) : tramo 0 n n
  | mas (t : ℕ) {k m : ℕ} : tramo k (52923+177147*t) m → tramo (k+1) (39158+131072*t) m

def hasta (n : ℕ) := ∃ S : ℕ → Prop, S (A n) ∧ (∀ x, S x → A n≤x) ∧
  ∀ x y, S x → paso x y → S y ∨
    (x=A n ∧ n ≡ 52923 [MOD 177147] ∧ ∃ m, y=A m ∧ G m=A n)

theorem completo (p : tramo k n m) (l : borde n) (h : m ≡ 0 [MOD 131072]) : hasta n := by
  induction p with
  | cero n =>
    refine ⟨fun z=>z=A n,rfl,fun x u=>u.ge,?_⟩
    rintro _ y rfl t
    rcases vecinos l t with a|a|a
    · exact .inl a
    · exact False.elim (para h (a ▸ viajero_paso t))
    exact .inr ⟨rfl,a⟩
  | mas t _ ih =>
    have d : 52923+177147*t ≡ 52923 [MOD 177147] := Nat.add_mul_mod_self_left _ _ _
    obtain ⟨S,a,b,c⟩ := ih (.inr d) h
    refine ⟨fun z=>z=A (39158+131072*t) ∨ S z,.inl rfl,?_,?_⟩
    · rintro x (f|f)
      · exact f.ge
      have e := (alto (39158+131072*t)).1
      rw [AA] at e
      exact e.le.trans (b x f)
    intro x y r q
    rcases r with rfl|r
    · rcases vecinos l q with f|f|f
      · exact .inl (.inl f)
      · rw [f,AA]
        exact .inl (.inr a)
      exact .inr ⟨rfl,f⟩
    rcases c x y r q with f|⟨_,_,v,f,g⟩
    · exact .inl (.inr f)
    have e := AA t
    have j : v=39158+131072*t := by rw [G] at g e;omega
    rw [f,j]
    exact .inl (.inl rfl)

theorem cerrado {S : ℕ → Prop}
    (h : ∀ x y, S x → paso x y → S y) (e : union17 x y) : S x ↔ S y := by
  induction e with
  | rel u v p => exact ⟨fun l=>h u v l p,fun l=>h v u l (simetria p)⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih2 => exact ih.trans ih2

theorem minimo_al_parar (p : tramo k n m) (a : n ≡ 0 [MOD 177147])
    (h : m ≡ 0 [MOD 131072]) : primera (A n) := by
  obtain ⟨S,q,b,c⟩ := completo p (.inl a) h
  have d (x y : ℕ) (u : S x) (t : paso x y) : S y := by
    rcases c x y u t with f|⟨_,f,_⟩
    · exact f
    unfold Nat.ModEq at a f
    omega
  exact fun y e=>b _ ((cerrado d e).mp q)

theorem precio (p : tramo k n m) :
    grupo 17 (A n) (A m) ∧ 2^k*A m≤3^k*A n := by
  induction p with
  | cero n => exact ⟨.refl _,le_rfl⟩
  | @mas t k m _ ih =>
    refine ⟨.trans _ _ _ (.rel _ _ (sube t)) ih.1,?_⟩
    have v := (alto (39158+131072*t)).2
    rw [AA] at v
    calc
      _ = 2*(2^k*A m) := by ring
      _ ≤ 2*(3^k*A (52923+177147*t)) := Nat.mul_le_mul_left _ ih.2
      _ = 3^k*(2*A (52923+177147*t)) := by ring
      _ ≤ 3^k*(3*A (39158+131072*t)) := Nat.mul_le_mul_left _ v.le
      _ = _ := by ring

theorem mismos_bits (p : tramo k n m) (q : tramo k v w) : n ≡ v [MOD 2^(17*k)] := by
  induction p generalizing v w with
  | cero n => simp [Nat.ModEq,Nat.mod_one]
  | @mas t k m r ih =>
    cases q with
    | mas a q =>
      have g := (ih q).add_left_cancel' 52923
      have b := Nat.ModEq.cancel_left_of_coprime
        (Nat.Coprime.pow_left (17*k) (by decide : Nat.Coprime 2 177147)) g
      rw [show 17*(k+1)=17+17*k by omega,pow_add]
      exact (b.mul_left' 131072).add_left 39158

end CodexBSegmento31483
#print axioms CodexBSegmento31483.minimo_al_parar
#print axioms CodexBSegmento31483.precio
#print axioms CodexBSegmento31483.mismos_bits
