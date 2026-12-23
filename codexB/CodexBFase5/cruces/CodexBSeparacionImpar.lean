import CodexBPendientesImpares

/- Codex B · El certificado de que dos rectas de pendiente impar
   son distintas puede elegirse para cualquier plazo. Queda una
   progresión entera en la que no se reúnen dentro de ese plazo. -/
namespace CodexBSeparacionImpar
open CodexBPendientesImpares Salidas Reinicios CodexBTrazo Filter
variable {x y a b D i j r : ℕ}

theorem divide (p : Odd a) (x D : ℕ) : ∃ r, r<2^D ∧ 2^D∣x+a*r := by
  induction D with
  | zero => exact ⟨0,by decide,one_dvd _⟩
  | succ d ih =>
    obtain ⟨r,l,k,h⟩ := ih
    have v := Nat.odd_iff.mp p
    rw [pow_succ']
    by_cases s : k%2=0
    · exact ⟨r,by omega,k/2,by rw [h,mul_comm 2 (2^d),mul_assoc,show 2*(k/2)=k by omega]⟩
    refine ⟨r+2^d,by omega,(k+a)/2,?_⟩
    rw [mul_add,←add_assoc,h,mul_comm a,mul_comm 2 (2^d),mul_assoc,
      show 2*((k+a)/2)=k+a by omega,mul_add]

theorem colapsa (p : 0<a) (l : a≤b) (u : 2^D∣x) (e : forma D x a=forma D y b) :
    x=y ∧ a=b := by
  obtain ⟨z,rfl⟩ := u
  obtain ⟨i,w⟩ := (nulo (x:=2^D*z) (y:=z) D).mpr rfl
  rw [forma,forma,Prod.mk.injEq,i,w,pow_zero,one_mul] at e
  have t : 3^peso D y≤1 := by
    apply le_of_mul_le_mul_right _ (by omega : 0<b)
    rw [one_mul,←e.2]
    exact l
  have h : peso D y=0 := by
    by_contra! h
    exact (not_lt_of_ge t) (one_lt_pow₀ (by decide : 1< (3:ℕ)) h)
  rw [h,pow_zero,one_mul] at e
  exact ⟨((nulo D).mp ⟨e.1.symm,h⟩).symm,e.2⟩

theorem izquierda (p : Odd a) (q : Odd b) (l : a≤b) (e : ¬(x=y ∧ a=b)) (D : ℕ) :
    ∃ r, r<2^D ∧ ∀ᶠ n:ℕ in atTop,
      ¬Cita D (x+a*(r+2^D*n)) (y+b*(r+2^D*n)) := by
  obtain ⟨r,w,g⟩ := divide p x D
  refine ⟨r,w,?_⟩
  by_contra h
  have h : ∃ᶠ n:ℕ in atTop, Cita D (x+a*(r+2^D*n)) (y+b*(r+2^D*n)) := h
  simp only [mul_add,←add_assoc,mul_left_comm a (2^D),mul_left_comm b (2^D)] at h
  have z := (corte p q).mp h
  have v := Nat.odd_iff.mp p
  obtain ⟨m,rfl⟩ := colapsa (by omega) l g z
  exact e ⟨Nat.add_right_cancel m,rfl⟩

theorem sim (g : Cita D x y) : Cita D y x := by
  obtain ⟨i,h,j,l,e⟩ := g
  exact ⟨j,l,i,h,e.symm⟩

theorem separa (p : Odd a) (q : Odd b) (e : ¬(x=y ∧ a=b)) (D : ℕ) :
    ∃ r, r<2^D ∧ ∀ᶠ n:ℕ in atTop,
      ¬Cita D (x+a*(r+2^D*n)) (y+b*(r+2^D*n)) := by
  rcases le_total a b with h|h
  · exact izquierda p q h e D
  obtain ⟨r,l,t⟩ := izquierda q p h (x:=y) (y:=x) (by tauto) D
  exact ⟨r,l,t.mono (fun _ s=>mt sim s)⟩

end CodexBSeparacionImpar
#print axioms CodexBSeparacionImpar.divide
#print axioms CodexBSeparacionImpar.colapsa
#print axioms CodexBSeparacionImpar.separa
