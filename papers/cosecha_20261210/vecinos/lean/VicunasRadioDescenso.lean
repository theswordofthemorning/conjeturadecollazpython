import VicunasCorte

namespace VicunasMenores

theorem cuarto_bloque (v : ℕ) (hv : 0 < v) :
    I 3 (8*v-5) = 9*v-5 ∧ S 3 (8*v-5) = 2 := by
  cases v with
  | zero => omega
  | succ v =>
    obtain ⟨hi, hs⟩ := traslado 3 3 v
    have hx : I 3 3 = 4 := by decide
    have hp : S 3 3 = 2 := by decide
    rw [hx,hp] at hi
    rw [hp] at hs
    norm_num at hi hs
    rw [show 8*(v+1)-5 = 3+8*v by omega]
    exact ⟨by omega, hs⟩

theorem cuarto_bloques (b u : ℕ) (hu : 0 < u) :
    I (3*b) (8^b*u-5) = 9^b*u-5 ∧ S (3*b) (8^b*u-5) = 2*b := by
  induction b generalizing u with
  | zero => simp [I,S]
  | succ b ih =>
    have hv : 0 < 8^b*u := by positivity
    obtain ⟨hb,hs⟩ := cuarto_bloque (8^b*u) hv
    obtain ⟨hi,hj⟩ := ih (9*u) (by omega)
    have he : 8^(b+1)*u = 8*(8^b*u) := by rw [pow_succ]; ring
    have hn : 9*(8^b*u) = 8^b*(9*u) := by ring
    have hf : 9^(b+1)*u = 9^b*(9*u) := by rw [pow_succ]; ring
    rw [show 3*(b+1)=3+3*b by omega,he,hf]
    obtain ⟨h₁,h₂⟩ := dividir 3 (3*b) (8*(8^b*u)-5)
    rw [hb,hn,hi] at h₁
    rw [hb,hs,hn,hj] at h₂
    exact ⟨h₁,by omega⟩

theorem cuarto_ventaja (t g : ℕ) (ht : 100 ≤ t) (hg : t/3 ≤ g+2) :
    3*t ≤ 10*g := by omega

theorem cuarto_desvio (t g a m : ℕ) (hg : 3*t ≤ 10*g) (he : g+m=a) :
    43*t ≤ 20*a ∨ 20*m+3*t ≤ 40*t := by omega

theorem cuarto_constantes :
    (32:ℕ)^20 > 27^20*3^3 ∧ 8*32^100 > 9*27^100*3^15 := by decide +kernel

end VicunasMenores

#print axioms VicunasMenores.cuarto_bloque
#print axioms VicunasMenores.cuarto_bloques
#print axioms VicunasMenores.cuarto_ventaja
#print axioms VicunasMenores.cuarto_desvio
#print axioms VicunasMenores.cuarto_constantes
