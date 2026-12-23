import CodexBFactorDeVuelta

/- Codex B · Dos coordenadas enteras deciden si hay conexión
   dentro de esta lista repetida. La suma de exponentes cuenta
   todos los enlaces y el resto distingue las cadenas. -/
namespace CodexBTachaVuelta
open CodexBFactorDeVuelta CodexBCuentaDeVueltas
variable {R : ℕ → ℕ → Prop} {L : ℕ → ℕ}
variable {A B x y i j k s t d e : ℕ}

def Juntos (R : ℕ → ℕ → Prop) (x y : ℕ) :=
  ∃ k, Veces R k x y ∨ Veces R k y x

theorem altura (p : Cambio R L A B) (m : Factores A B (L x) i j d) :
    (∃ y, Veces R k x y) ↔ k ≤ i := by
  rw [CodexBCuentaDeVueltas.existe p]
  exact hasta (by have := p.factor;omega) p.cop m

theorem avanza (p : Cambio R L A B) (m : Factores A B (L x) i j d)
    (w : Veces R k x y) : Factores A B (L y) (i-k) (j+k) d := by
  have h := (altura p m).mp ⟨_,w⟩
  have a : 0<A := by have := p.factor;omega
  refine ⟨m.pos,m.dos,m.tres,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<A^k)
  rw [formula p w,m.valor,pow_add]
  calc
    _ = A^i*(B^j*B^k)*d := by ring
    _ = _ := by
      rw [show A^k*(A^(i-k)*(B^j*B^k)*d)=A^(i-k)*A^k*(B^j*B^k)*d by ring,
        Nat.pow_sub_mul_pow _ h]

theorem como (p : Cambio R L A B) (b : 0<B) (m : Factores A B (L x) i j d)
    (n : Factores A B (L y) s t e) :
    Veces R k x y ↔ i=s+k ∧ j+k=t ∧ d=e := by
  constructor
  · intro w
    have l := (altura p m).mp ⟨_,w⟩
    obtain ⟨f,g,h⟩ := CodexBFactorDeVuelta.unico (by have := p.factor;omega) b
      p.cop (avanza p m w) n
    exact ⟨by omega,g,h⟩
  rintro ⟨a,c,f⟩
  rw [CodexBCuentaDeVueltas.exacta p,m.valor,n.valor,a,←c,f,pow_add,pow_add]
  ring

theorem criterio (p : Cambio R L A B) (b : 0<B) (m : Factores A B (L x) i j d)
    (n : Factores A B (L y) s t e) :
    Juntos R x y ↔ i+j=s+t ∧ d=e := by
  constructor
  · rintro ⟨k,h|h⟩
    · rw [como p b m n] at h;omega
    rw [como p b n m] at h;omega
  intro h
  rcases le_total s i with a|a
  · exact ⟨i-s,.inl ((como p b m n).mpr (by omega))⟩
  exact ⟨s-i,.inr ((como p b n m).mpr (by omega))⟩

theorem posicion (p : Cambio R L A B) (q : Cambio (fun x y=>R y x) L B A)
    (m : Factores A B (L x) i j d) (h : t ≤ i+j) :
    ∃! y, Factores A B (L y) (i+j-t) t d := by
  have w : ∃ y, Factores A B (L y) (i+j-t) t d := by
    rcases le_total j t with c|c
    · obtain ⟨y,g⟩ := (altura p m (k:=t-j)).mpr (by omega)
      have u := avanza p m g
      rw [show i-(t-j)=i+j-t by omega,show j+(t-j)=t by omega] at u
      exact ⟨_,u⟩
    obtain ⟨y,g⟩ := (altura q (cambia m) (k:=j-t)).mpr (by omega)
    have u := cambia (avanza q (cambia m) g)
    rw [show i+(j-t)=i+j-t by omega,show j-(j-t)=t by omega] at u
    exact ⟨_,u⟩
  obtain ⟨y,f⟩ := w
  exact ⟨y,f,fun z u=>p.inj (u.valor.trans f.valor.symm)⟩

end CodexBTachaVuelta
#print axioms CodexBTachaVuelta.altura
#print axioms CodexBTachaVuelta.como
#print axioms CodexBTachaVuelta.criterio
#print axioms CodexBTachaVuelta.posicion
