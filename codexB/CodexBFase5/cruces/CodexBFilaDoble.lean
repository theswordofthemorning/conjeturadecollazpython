import CodexBFranjaPadres

/- Codex B · Un mismo bit para todos los radios y una misma
   fecha de descenso para todos los restos del módulo. -/
namespace CodexBFilaDoble
open CodexBInterior CodexBPerdida CodexBBalanceDoble CodexBClaseComun
open CodexBFranjaPadres CodexBCopiaOrdenada CodexBTamanoSocio CodexBPosicion
open IgualdadIdentitaria
variable {P : ℕ → Prop} {m y r M K L B p a D w j n i e R : ℕ} {σ : Prop}

def Bit (P : ℕ → Prop) (R e n : ℕ) := Franja P R n ∧ ¬P (2*n+e)

theorem fija (h : ∀ R, ¬Raro (Cambio P R)) : ∃ e<2, ∀ R, ¬Raro (Bit P R e) := by
  by_contra! q
  obtain ⟨u,a⟩ := q 0 (by decide)
  obtain ⟨v,b⟩ := q 1 (by decide)
  apply h (u+v)
  apply (a.union b).menor
  rintro n ⟨⟨l,g⟩,e,z,f⟩
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
  · exact Or.inl ⟨⟨by omega,fun i c d=>g i (by omega) (by omega)⟩,f⟩
  · exact Or.inr ⟨⟨by omega,fun i c d=>g i (by omega) (by omega)⟩,f⟩

theorem un_resto (b : 0<m) (l : 0<y) (h : ¬Identicos m y) (k : r<M) (σ : Prop) :
    ∃ e<2, ∀ R, ¬Raro (Bit (fun t=>Grupo m σ (r+M*t)) R e) :=
  fija (fun R=>una b l h k R σ)

def origen (M a D j i r : ℕ) := r+M*(a+2^D*j+i)
def destino (M w j : ℕ) := 1+periodo M w*j

structure Filas (M L B p a D w : ℕ) : Prop where
  pos : 0<M
  peso : 0<w
  alto : B<a
  rango : a+L<2^D
  todas : ∀ j i, i≤L → ∀ r<M, Sitio D w p (origen M a D j i r) (destino M w j)

theorem fabrica (k : 0<M) (L B p : ℕ) : ∃ a D w, Filas M L B p a D w := by
  obtain ⟨v,z,f⟩ := construye k L
  obtain ⟨H,g⟩ := f v le_rfl B p
  obtain ⟨t,c⟩ := g H le_rfl
  have q (j : ℕ) : (destino M v j)%3≠0 := by
    have d : 3∣periodo M v*j :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : v≠0)) M) j
    unfold destino;omega
  have d (j i : ℕ) (l : i≤L) (r : ℕ) (u : r<M) :
      Sitio H v p (origen M (t 1) H j i r) (destino M v j) := by
    have e := (c.2 _ (q j)).2 i l r u
    rwa [show t (destino M v j)=t 1+2^H*j from c.1 1 j] at e
  refine ⟨t 1,H,v,k,z,(c.2 1 (by decide)).1,?_,d⟩
  have a := (limites (d 0 L le_rfl 0 k).1.1).1
  simp only [origen,destino,mul_zero,add_zero,zero_add,mul_one] at a
  have pp : 1<3^v := one_lt_pow₀ (by decide) (by omega)
  have l := (c.2 1 (by decide)).1
  have e : 0<M*(t 1+L) := Nat.mul_pos k (by omega)
  exact (Nat.le_mul_of_pos_left _ k).trans_lt
    ((lt_mul_of_one_lt_left e pp).trans_le a)

def Todos (M L a D m : ℕ) (σ : Prop) (j : ℕ) :=
  ∀ i≤L, ∀ r<M, Grupo m σ (origen M a D j i r)

def Vuelco (M L a D m : ℕ) (σ : Prop) (R e n : ℕ) :=
  Franja (Todos M L a D m σ) R n ∧ Todos M L a D m (¬σ) (2*n+e)

theorem conserva (s : Filas M L B p a D w) (l : i≤L) (u : r<M) :
    Grupo m σ (origen M a D j i r) ↔ Grupo m σ (destino M w j) :=
  signo ⟨D+w,0,(limites (s.todas j i l r u).1.1).2.2⟩

theorem uniforme (s : Filas M L B p a D w) (b : 0<m) (l : 0<y)
    (h : ¬Identicos m y) (σ : Prop) :
    ∃ e<2, ∀ R, ¬Raro (Vuelco M L a D m σ R e) := by
  have d : 1<periodo M w :=
    (show 1<3^w from one_lt_pow₀ (by decide) (by have := s.peso;omega)).trans_le
      (Nat.le_mul_of_pos_right _ s.pos)
  obtain ⟨e,k,g⟩ := un_resto b l h d σ
  refine ⟨e,k,fun R t=>g R (t.menor ?_)⟩
  rintro n ⟨⟨r,v⟩,q⟩
  refine ⟨⟨r,?_⟩,?_⟩
  · intro j u x i o a z
    exact (conserva s o z).mpr (v j u x)
  · intro i o a z
    apply (conserva s o z).mpr
    change ¬Grupo m σ (destino M w (2*n+e)) at q
    unfold Grupo at q ⊢
    tauto

theorem todas_las_filas (k : 0<M) (L B p : ℕ) :
    ∃ a D w, Filas M L B p a D w ∧
    ∀ m y, 0<m → 0<y → ¬Identicos m y → ∀ σ : Prop,
    ∃ e<2, ∀ R, ¬Raro (Vuelco M L a D m σ R e) := by
  obtain ⟨a,D,w,s⟩ := fabrica k L B p
  exact ⟨a,D,w,s,fun _ _ b l h σ=>uniforme s b l h σ⟩

end CodexBFilaDoble
#print axioms CodexBFilaDoble.fija
#print axioms CodexBFilaDoble.un_resto
#print axioms CodexBFilaDoble.fabrica
#print axioms CodexBFilaDoble.uniforme
#print axioms CodexBFilaDoble.todas_las_filas
