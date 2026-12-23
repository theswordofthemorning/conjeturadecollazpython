import CodexBUnBitDecideLaPareja

/- Codex B · R280. Entre los índices de x+2^L*q*t, q impar,
   la persistencia en d cifras más ocupa una clase módulo 2^d.
   La ruptura en la siguiente ocupa una clase módulo 2^(d+1). -/
namespace CodexBRamificacionDeUnaFecha
open CodexBUnBitDecideLaPareja (Coincide copia sigue bifurca)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y q i j n L d a b : ℕ}
set_option maxHeartbeats 1600000

def X (x L q t : ℕ) := x+2^L*q*t
def Sale (x i j n : ℕ) := Coincide x i j n ∧ ¬Coincide x i j (n+1)

theorem conserva (x L q t : ℕ) : x ≡ X x L q t [MOD 2^L] := by
  rw [X,mul_assoc]
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by rw [Nat.add_sub_cancel_left];exact dvd_mul_right _ _)

theorem compara (x L : ℕ) (c : Nat.Coprime 2 q) :
    X x L q a ≡ X x L q b [MOD 2^(L+d)] ↔ a ≡ b [MOD 2^d] := by
  rw [X,X,pow_add,mul_assoc,mul_assoc]
  exact ⟨fun h=>Nat.ModEq.cancel_left_of_coprime (c.pow_left d)
    (Nat.ModEq.mul_left_cancel' (by positivity : 2^L≠0) (Nat.ModEq.add_left_cancel' _ h)),
    fun h=>(((h.mul_left q).mul_left' (2^L)).add_left x)⟩

theorem juntos (l : i<j) (a : Sale x i j n) (b : x ≡ y [MOD 2^j]) :
    Sale y i j n ↔ x ≡ y [MOD 2^(j+n+1)] := by
  constructor
  · intro g
    by_contra h
    exact a.2 ((bifurca l a.1 ((sigue l a.1 b).mp g.1) h).mpr g.2)
  intro h
  exact ⟨(copia h l.le (by omega)).mp a.1,fun e=>a.2 ((copia h l.le (by omega)).mpr e)⟩

theorem dos (l : i<j) (c : Nat.Coprime 2 q) (e : L=j+n)
    (g : Coincide (X x L q a) i j (n+d)) :
    ∃ u v, Coincide (X x L q u) i j (n+d+1) ∧ Sale (X x L q v) i j (n+d) := by
  let b := a+2^d
  have r : X x L q a ≡ X x L q b [MOD 2^(j+(n+d))] := by
    rw [show j+(n+d)=L+d by omega,compara _ _ c]
    unfold b
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by rw [Nat.add_sub_cancel_left])
  have p : ¬X x L q a ≡ X x L q b [MOD 2^(j+(n+d)+1)] := by
    rw [show j+(n+d)+1=L+(d+1) by omega,compara _ _ c]
    unfold b
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact fun v=>(Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self d)).not_ge
      (Nat.le_of_dvd (by positivity) v)
  have k := bifurca l g r p
  by_cases h : Coincide (X x L q b) i j (n+d+1)
  · exact ⟨b,a,h,g,fun w=>k.mp w h⟩
  exact ⟨a,b,k.mpr h,(copia r l.le le_rfl).mp g,h⟩

theorem existe (l : i<j) (c : Nat.Coprime 2 q) (e : L=j+n)
    (g : Coincide x i j n) (d : ℕ) : ∃ a, Coincide (X x L q a) i j (n+d) := by
  induction d with
  | zero => exact ⟨0,by simp only [X,mul_zero,add_zero];exact g⟩
  | succ d ih =>
    obtain ⟨a,r⟩ := ih
    obtain ⟨u,_,h,_⟩ := dos l c e r
    exact ⟨u,h⟩

theorem una (l : i<j) (c : Nat.Coprime 2 q) (e : L=j+n)
    (g : Coincide x i j n) (d : ℕ) :
    ∃ a<2^d, ∀ t, Coincide (X x L q t) i j (n+d) ↔ t%2^d=a := by
  obtain ⟨a,v⟩ := existe l c e g d
  refine ⟨a%2^d,Nat.mod_lt _ (by positivity),fun t=>?_⟩
  have u := (conserva x L q a).symm.trans (conserva x L q t)
  rw [sigue l v (Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : j≤L)) u),
    show j+(n+d)=L+d by omega,compara _ _ c]
  exact eq_comm

theorem otra (l : i<j) (c : Nat.Coprime 2 q) (e : L=j+n)
    (g : Coincide x i j n) (d : ℕ) :
    ∃ a<2^(d+1), ∀ t, Sale (X x L q t) i j (n+d) ↔ t%2^(d+1)=a := by
  obtain ⟨a,v⟩ := existe l c e g d
  obtain ⟨_,b,_,h⟩ := dos l c e v
  refine ⟨b%2^(d+1),Nat.mod_lt _ (by positivity),fun t=>?_⟩
  have u := (conserva x L q b).symm.trans (conserva x L q t)
  rw [juntos l h (Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : j≤L)) u),
    show j+(n+d)+1=L+(d+1) by omega,compara _ _ c]
  exact eq_comm

end CodexBRamificacionDeUnaFecha
#print axioms CodexBRamificacionDeUnaFecha.conserva
#print axioms CodexBRamificacionDeUnaFecha.compara
#print axioms CodexBRamificacionDeUnaFecha.juntos
#print axioms CodexBRamificacionDeUnaFecha.dos
#print axioms CodexBRamificacionDeUnaFecha.existe
#print axioms CodexBRamificacionDeUnaFecha.una
#print axioms CodexBRamificacionDeUnaFecha.otra

