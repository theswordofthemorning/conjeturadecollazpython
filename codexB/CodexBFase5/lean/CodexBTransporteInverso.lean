import CodexBPaso

/- Codex B · Por encima de un umbral fijo se transporta la lista completa.
   Los destinos pueden crecer. La igualdad de ventajas es exacta. -/
namespace CodexBTransporteInverso
open Salidas Reinicios Cota PrecioCamino PrecioInverso CodexBFijo CodexBRelevo CodexBCapas
open IgualdadIdentitaria
variable {x y z a b d i j h k v q : ℕ}

def Factor (d y : ℕ) : ℚ := (2:ℚ)*minimo d y / minimo (d+1) y
def Umbral (q : ℕ) : ℚ := ((q:ℚ)+1) / q
def Sobre (q d y : ℕ) : Prop := 3≤y ∧ Umbral q < Factor d y
def Dest (d x : ℕ) := iterar (d+1) x

theorem supera (hq : 0<q) (hy : 0<y) :
    Umbral q < Factor d y ↔ (q+1)*minimo (d+1) y < 2*q*minimo d y := by
  have py := positivo (d+1) hy
  unfold Factor Umbral
  rw [div_lt_div_iff₀ (by positivity) (by positivity),mul_right_comm (2:ℚ)]
  exact_mod_cast Iff.rfl

theorem avanza_dest (d x : ℕ) : Dest (d+1) x = T (Dest d x) := by
  unfold Dest
  rw [Salidas.sumar]
  rfl

theorem cambia (hx : 0<x) :
    ∃ D, ∀ d≥D, Factor (d+1) (Dest (d+1) x)=Factor d (Dest d x) := by
  obtain ⟨a,u⟩ := paso_fijo hx
  obtain ⟨b,t⟩ := paso_fijo (show 0<T x from BasesPadres.positivo 1 x hx)
  refine ⟨a+b,?_⟩
  intro d hd
  have h : minimo (d+1) (Dest (d+1) x)=3^(Dest d x%2)*minimo d (Dest d x) :=
    t d (by omega)
  have k : minimo (d+1+1) (Dest (d+1) x)=3^(Dest d x%2)*minimo (d+1) (Dest d x) :=
    u (d+1) (by omega)
  have p := positivo (d+1) (show 0<Dest d x from BasesPadres.positivo _ x hx)
  unfold Factor
  rw [h,k,Nat.cast_mul,Nat.cast_mul]
  field_simp

theorem moviles (hx : 0<x) :
    ∃ D, ∀ d≥D, (3≤Dest d x ↔ 3≤Dest (d+1) x) ∧
      Factor d (Dest d x)=Factor (d+1) (Dest (d+1) x) := by
  obtain ⟨k,t⟩ := cambia hx
  have p (d i : ℕ) (hi : d≤i) (h : 3≤Dest i x) : 3≤Dest d x := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    clear hi
    induction j with
    | zero => exact h
    | succ j ih => rw [←add_assoc,avanza_dest] at h;exact ih (previo h)
  by_cases h : ∃ i, Dest i x<3
  · obtain ⟨i,u⟩ := h
    refine ⟨i+k,?_⟩
    intro d hd
    exact ⟨⟨fun b => False.elim (u.not_ge (p i d (by omega) b)),
      fun b => p d (d+1) (by omega) b⟩,(t d (by omega)).symm⟩
  · push Not at h
    exact ⟨k,fun d hd => ⟨iff_of_true (h d) (h _),(t d hd).symm⟩⟩

/-- Un umbral concreto limita todos los orígenes que pueden ganarlo,
    no sólo uno por cada plazo. -/
theorem testigo (hq : 0<q) (s : Sobre q d y) :
    ∃ x, 0<x ∧ 3*x<q ∧ x%2=1 ∧ Dest d x=y := by
  obtain ⟨x,rfl,f⟩ := logrado (d+1) y
  have g : CodexBFijo.Gana x (d+1) x := ⟨rfl,f.symm⟩
  have t := (supera hq (by have := s.1;omega)).mp s.2
  rw [f] at t
  have u := Nat.mul_le_mul_left (2*q) (primera d x)
  have e := separa d x
  have b := t.trans_le u
  have i : x%2=1 := by
    by_contra! p
    rw [show x%2=0 by omega,mul_zero] at e
    have n := Nat.mul_le_mul_left q e.le
    have m := Nat.mul_le_mul_left q e.ge
    linarith only [b,n,m,Nat.zero_le (bruto (d+1) x)]
  rw [i,mul_one] at e
  have w : bruto (d+1) x=3^peso d (T x)*(3*x) := by
    rw [bruto,peso,i,pow_add,pow_one]
    ring
  refine ⟨x,by omega,?_,i,rfl⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=3^peso d (T x))
  linarith only [b,w,congrArg (fun n => q*n) e]

/-- Un mismo corte sirve para todas las parejas de una lista finita. -/
theorem juntas (B : ℕ) :
    ∃ D, ∀ d≥D, ∀ x<B, 0<x →
      (3≤Dest d x ↔ 3≤Dest (d+1) x) ∧
      Factor d (Dest d x)=Factor (d+1) (Dest (d+1) x) ∧
      ∀ z<B, Dest (d+1) z=Dest (d+1) x → Dest d z=Dest d x := by
  induction B with
  | zero => exact ⟨0,fun _ _ x hx => False.elim (by omega)⟩
  | succ B ih =>
    obtain ⟨D,h⟩ := ih
    obtain ⟨L,a⟩ := comunes B (B+1)
    have s : ∃ k, 0<B → ∀ d≥k, (3≤Dest d B ↔ 3≤Dest (d+1) B) ∧
        Factor d (Dest d B)=Factor (d+1) (Dest (d+1) B) := by
      by_cases p : 0<B
      · obtain ⟨k,r⟩ := moviles p
        exact ⟨k,fun _ => r⟩
      · exact ⟨0,fun t => False.elim (p t)⟩
    obtain ⟨k,c⟩ := s
    refine ⟨D+L+k,?_⟩
    intro d hd x hx px
    have r (z : ℕ) (hz : z<B+1) (p : Dest (d+1) z=Dest (d+1) B) : Dest d z=Dest d B :=
      a (d+1) (by omega) z hz (d+1+1) p
    rcases lt_or_eq_of_le (show x≤B by omega) with g|g
    · obtain ⟨u,v,f⟩ := h d (by omega) x g px
      refine ⟨u,v,?_⟩
      intro z hz p
      rcases lt_or_eq_of_le (show z≤B by omega) with b|b
      · exact f z b p
      · subst z
        exact (r x hx p.symm).symm
    · subst x
      have b := c px d (by omega)
      exact ⟨b.1,b.2,r⟩

def Transporte (q d : ℕ) : Prop :=
  (∀ y, Sobre q d y → Sobre q (d+1) (T y) ∧ Factor d y=Factor (d+1) (T y)) ∧
  (∀ y z, Sobre q d y → Sobre q d z → T y=T z → y=z) ∧
  (∀ z, Sobre q (d+1) z → ∃ y, Sobre q d y ∧ T y=z)

/-- Por encima del umbral, T es una biyección que conserva el factor. -/
theorem transporte (hq : 0<q) : ∃ D, ∀ d≥D, Transporte q d := by
  obtain ⟨D,s⟩ := juntas q
  refine ⟨D,?_⟩
  intro d hd
  refine ⟨?_,?_,?_⟩
  · intro y u
    obtain ⟨x,hx,b,_,rfl⟩ := testigo hq u
    obtain ⟨e,f,_⟩ := s d hd x (by omega) hx
    rw [←avanza_dest]
    exact ⟨⟨e.mp u.1, f ▸ u.2⟩,f⟩
  · intro y z u v h
    obtain ⟨x,hx,b,_,rfl⟩ := testigo hq u
    obtain ⟨t,_,c,_,rfl⟩ := testigo hq v
    rw [←avanza_dest,←avanza_dest] at h
    exact ((s d hd x (by omega) hx).2.2 t (by omega) h.symm).symm
  · intro z v
    obtain ⟨x,hx,b,_,rfl⟩ := testigo hq v
    obtain ⟨e,f,_⟩ := s d hd x (by omega) hx
    refine ⟨Dest d x,⟨e.mpr v.1,?_⟩,(avanza_dest _ _).symm⟩
    rw [f]
    exact v.2

end CodexBTransporteInverso

#print axioms CodexBTransporteInverso.cambia
#print axioms CodexBTransporteInverso.testigo
#print axioms CodexBTransporteInverso.transporte
