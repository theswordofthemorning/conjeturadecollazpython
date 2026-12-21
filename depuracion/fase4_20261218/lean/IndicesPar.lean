import PrefijosPar

/- Las dos evoluciones expresadas en el mismo parámetro tienen la misma
   partición a cada profundidad si las dos pendientes iniciales son impares. -/
namespace PrefijosPar
open Salidas Reinicios Cota
variable {p q i t u k : ℕ}

def registro (a p t : ℕ) : Serie := fun j => (peso j (a+p*t):ℤ)

theorem incrementa (j x : ℕ) :
    peso (j+1) x = peso j x + iterar j x % 2 := by
  rw [sumaPeso]
  simp [peso]

theorem binario (a p t : ℕ) : Binaria (registro a p t) := by
  refine ⟨by simp [registro,peso],?_⟩
  intro j
  unfold registro
  rw [incrementa]
  omega

theorem desplaza (a p t j z : ℕ) :
    iterar j (a+p*(t+2^j*z))=iterar j (a+p*t) + 3^peso j (a+p*t)*p*z := by
  rw [show a+p*(t+2^j*z)=a+p*t+2^j*(p*z) by ring,(alzar _ _ _).1]
  ring

theorem conserva (a p t j z : ℕ) :
    Comun (registro a p t) (registro a p (t+2^j*z)) j := by
  intro k hj
  unfold registro
  have e : a+p*(t+2^j*z) = a+p*t+2^k*(p*2^(j-k)*z) := by
    conv_lhs => rw [show 2^j=2^k*2^(j-k) by rw [←pow_add,Nat.add_sub_of_le hj]]
    ring
  rw [e,(alzar _ _ _).2]

theorem reconoce (a : ℕ) (hp : p%2=1) (tu : t≤u) (i : ℕ) :
    Comun (registro a p t) (registro a p u) i ↔ ∃ z, u=t+2^i*z := by
  refine ⟨?_,by rintro ⟨z,rfl⟩;exact conserva _ _ _ _ _⟩
  induction i with
  | zero =>
    intro _
    exact ⟨u-t,by simp;omega⟩
  | succ i ih =>
    intro h
    obtain ⟨z,rfl⟩ := ih (fun j hj => h j (by omega))
    have e := h i (by omega)
    have d := h (i+1) le_rfl
    unfold registro at e d
    rw [incrementa,incrementa,desplaza,Nat.add_mod,
      Nat.mul_mod (3^_ * p),Cota.impar _ _ hp] at d
    obtain ⟨v,hv⟩ : ∃ v, z=2*v := ⟨z/2,by omega⟩
    exact ⟨v,by rw [hv,pow_succ];ring⟩

theorem paralelo (a b : ℕ) (hp : p%2=1) (hq : q%2=1) (t u i : ℕ) :
    Comun (registro a p t) (registro a p u) i ↔
    Comun (registro b q t) (registro b q u) i := by
  rcases Nat.le_total t u with h|h
  · rw [reconoce a hp h,reconoce b hq h]
  · have e (x y : Serie) : Comun x y i ↔ Comun y x i :=
      ⟨fun s j l => (s j l).symm,fun s j l => (s j l).symm⟩
    exact (e _ _).trans (((reconoce a hp h i).trans
      (reconoce b hq h i).symm).trans (e _ _))

theorem realiza (a : ℕ) (hp : p%2=1) {x : Serie} (h : Binaria x) (n : ℕ) :
    ∃ t < 2^n, Comun (registro a p t) x n := by
  induction n with
  | zero =>
    refine ⟨0,by decide,?_⟩
    intro j l
    rw [show j=0 by omega,h.1,(binario _ _ _).1]
  | succ n ih =>
    obtain ⟨t,l,e⟩ := ih
    have v := conserva a p t n 1
    rw [mul_one] at v
    have d : ¬ Comun (registro a p t) (registro a p (t+2^n)) (n+1) := by
      rw [reconoce a hp (by omega)]
      rintro ⟨z,hz⟩
      rw [pow_succ,mul_assoc] at hz
      have u := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^n)
        (show 2^n*1 = 2^n*(2*z) by omega)
      omega
    by_cases m : registro a p t (n+1) = x (n+1)
    · refine ⟨t,by rw [pow_succ];omega,?_⟩
      intro j hj
      rcases (show j≤n ∨ j=n+1 by omega) with u|rfl
      · exact e j u
      · exact m
    · have ne : registro a p t (n+1) ≠ registro a p (t+2^n) (n+1) := by
        intro g
        apply d
        intro j hj
        rcases (show j≤n ∨ j=n+1 by omega) with u|rfl
        · exact v j u
        · exact g
      refine ⟨t+2^n,by rw [pow_succ];omega,?_⟩
      intro j hj
      rcases (show j≤n ∨ j=n+1 by omega) with u|rfl
      · exact (v j u).symm.trans (e j u)
      · have l₁ := (binario a p t).2 n
        have l₂ := (binario a p (t+2^n)).2 n
        have l₃ := h.2 n
        have l₄ := v n le_rfl
        have l₅ := e n le_rfl
        omega

#print axioms paralelo
#print axioms realiza
end PrefijosPar
