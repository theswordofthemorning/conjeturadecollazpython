import CodexBIndiceDeVuelta

/- Codex B · Criterio exacto para cualquier número de copias
   de una lista que vuelve al padre de inicio. La misma prueba
   cubre las dos direcciones al intercambiar los factores. -/
namespace CodexBCuentaDeVueltas
variable {a b k n x y z : ℕ} {R : ℕ → ℕ → Prop} {L : ℕ → ℕ}

def Veces (R : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | 0,x,y => x=y
  | k+1,x,y => ∃ z, R x z ∧ Veces R k z y

structure Cambio (R : ℕ → ℕ → Prop) (L : ℕ → ℕ) (a b : ℕ) : Prop where
  factor : 1<a
  cop : a.Coprime b
  pos : ∀ x, 0<L x
  inj : ∀ {x y}, L x=L y → x=y
  dominio : ∀ x, (∃ y, R x y) ↔ a∣L x
  ley : ∀ {x y}, R x y → a*L y=b*L x

theorem formula (p : Cambio R L a b) (h : Veces R k x y) : a^k*L y=b^k*L x := by
  induction k generalizing x with
  | zero => rw [Veces] at h;rw [h,pow_zero,pow_zero]
  | succ k ih =>
    rw [Veces] at h
    obtain ⟨z,e,f⟩ := h
    rw [pow_succ',mul_assoc,ih f,mul_left_comm,p.ley e,←mul_assoc,←pow_succ]

theorem condicion (p : Cambio R L a b) (h : Veces R k x y) : a^k∣L x :=
  (p.cop.pow k k).dvd_of_dvd_mul_left ⟨_,(formula p h).symm⟩

theorem existe (p : Cambio R L a b) (k x : ℕ) : (∃ y, Veces R k x y) ↔ a^k∣L x := by
  refine ⟨fun ⟨_,g⟩=>condicion p g,?_⟩
  induction k generalizing x with
  | zero => exact fun _=>⟨x,by rw [Veces]⟩
  | succ k ih =>
    intro g
    rw [pow_succ'] at g
    obtain ⟨z,f⟩ := (p.dominio x).mpr (dvd_trans (dvd_mul_right _ _) g)
    have h : a^k∣L z := by
      apply Nat.dvd_of_mul_dvd_mul_left (by have := p.factor;omega : 0<a)
      rw [p.ley f]
      exact dvd_mul_of_dvd_right g _
    obtain ⟨y,t⟩ := ih z h
    exact ⟨y,by rw [Veces];exact ⟨z,f,t⟩⟩

theorem exacta (p : Cambio R L a b) (k x y : ℕ) :
    Veces R k x y ↔ a^k*L y=b^k*L x := by
  refine ⟨formula p,fun e=>?_⟩
  obtain ⟨z,f⟩ := (existe p k x).mpr
    ((p.cop.pow k k).dvd_of_dvd_mul_left ⟨_,e.symm⟩)
  have h : 0<a := by have := p.factor;omega
  have u := p.inj (Nat.eq_of_mul_eq_mul_left (by positivity : 0<a^k)
    (e.trans (formula p f).symm))
  rwa [u]

theorem unico (p : Cambio R L a b) (h : Veces R k x y) (q : Veces R k x z) : y=z := by
  have g : 0<a := by have := p.factor;omega
  exact p.inj (Nat.eq_of_mul_eq_mul_left (by positivity : 0<a^k)
    ((formula p h).trans (formula p q).symm))

theorem finito (p : Cambio R L a b) (h : Veces R k x y) : k<L x := by
  have t := Nat.le_of_dvd (p.pos x) (condicion p h)
  exact lt_of_lt_of_le Nat.lt_two_pow_self
    ((Nat.pow_le_pow_left (show 2≤a from p.factor) _).trans t)

theorem ultimo (p : Cambio R L a b) (h : Veces R k x y) : (¬∃ z, R y z) ↔ ¬a^(k+1)∣L x := by
  have g : 0<a := by have := p.factor;omega
  rw [p.dominio,pow_succ]
  apply not_congr
  constructor
  · intro e
    apply (p.cop.pow (k+1) k).dvd_of_dvd_mul_left
    rw [pow_succ,←formula p h]
    exact mul_dvd_mul_left _ e
  intro e
  apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<a^k)
  rw [formula p h]
  exact dvd_mul_of_dvd_right e _

end CodexBCuentaDeVueltas
#print axioms CodexBCuentaDeVueltas.condicion
#print axioms CodexBCuentaDeVueltas.existe
#print axioms CodexBCuentaDeVueltas.exacta
#print axioms CodexBCuentaDeVueltas.unico
#print axioms CodexBCuentaDeVueltas.finito
#print axioms CodexBCuentaDeVueltas.ultimo
