import CodexBInvarianteEncuentro

/- Codex B · Mínimo sobre todas las fechas. El coste de redondear a
   vueltas completas se acota con una constante que sólo depende del ciclo. -/
namespace CodexBRedondeoEncuentro
open CodexBMargenMinimo CodexBVueltaAtajo CodexBInvarianteEncuentro
open CodexBPerfilEncuentro Salidas Reinicios
noncomputable section
variable {x z h w d e : ℕ} {a b X Y L : ℝ}

theorem det_le (p : 0≤a) (q : 0≤b) (u : |X|≤L) (v : |Y|≤L) :
    |b*X-a*Y|≤(a+b)*L := by
  rw [add_mul,add_comm (a*L)]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg p,abs_of_nonneg q]
  exact add_le_add (mul_le_mul_of_nonneg_left u q) (mul_le_mul_of_nonneg_left v p)

theorem cota (v : Vuelta z h w) (t : iterar d x=iterar e z) :
    |J h w x z d e|≤((h:ℝ)+w)*minimo z x := by
  obtain ⟨i,j,u,r⟩ := toca ((CodexBIdentidad.shortcut _ _).mpr ⟨_,_,t⟩)
  rw [constante v t u,←r,lectura]
  exact det_le (by positivity) (by positivity) (le_max_left _ _) (le_max_right _ _)

theorem comun (v : Vuelta z h w) (t : iterar d x=iterar e z) : Vuelta x h w := by
  obtain ⟨p,r,b⟩ := v
  refine ⟨p,d+r,?_⟩
  rw [sumar,t,←sumar,Nat.add_comm e,sumar]
  exact gira b e

theorem resta (v : Vuelta z h w) (t : iterar d x=iterar e z)
    (p : 0≤tiempo d e+impares x z d e) :
    ∃ i j, iterar i x=iterar j z ∧ |tiempo i j+impares x z i j|≤(h:ℝ)+w := by
  let L := tiempo d e+impares x z d e
  let A := (h:ℝ)+w
  have posA : 0<A := by have := v.1;unfold A;positivity
  let q := ⌊L/A⌋₊
  have u : (q:ℝ)*A≤L := (le_div_iff₀ posA).mp (Nat.floor_le (div_nonneg p posA.le))
  have g : L<((q:ℝ)+1)*A := (div_lt_iff₀ posA).mp (Nat.lt_floor_add_one _)
  obtain ⟨i,j,b,f,r⟩ := traslada v t q
  refine ⟨i,j,b,?_⟩
  rw [f,r]
  unfold L A at *
  exact abs_le.mpr ⟨by linarith only [posA,u],by linarith only [g]⟩

theorem cerca (v : Vuelta z h w) (t : iterar d x=iterar e z) :
    ∃ i j, iterar i x=iterar j z ∧ |tiempo i j+impares x z i j|≤(h:ℝ)+w := by
  rcases le_total 0 (tiempo d e+impares x z d e) with p|p
  · exact resta v t p
  obtain ⟨i,j,u,r⟩ := resta (comun v t) t.symm (by unfold tiempo impares at *;linarith)
  refine ⟨j,i,u.symm,?_⟩
  rw [←abs_neg,show -(tiempo j i+impares x z j i)=tiempo i j+impares z x i j by
    unfold tiempo impares;ring]
  exact r

theorem orden (p : 0≤a) (q : 0≤b) (u : |X+Y|≤a+b) :
    (a+b)*max |X| |Y|≤|b*X-a*Y|+(a+b)^2 := by
  have t := add_nonneg p q
  have h (c : ℝ) (l : 0≤c) (k : c≤a+b) : |c*(X+Y)|≤(a+b)^2 := by
    rw [abs_mul,abs_of_nonneg l,pow_two]
    exact mul_le_mul k u (abs_nonneg _) t
  rw [mul_max_of_nonneg _ _ t,←abs_of_nonneg t,←abs_mul,←abs_mul,abs_of_nonneg t]
  apply max_le
  · rw [show (a+b)*X=b*X-a*Y+a*(X+Y) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (h _ p (by linarith)))
  rw [show (a+b)*Y=-(b*X-a*Y)+b*(X+Y) by ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_neg _).le (h _ q (by linarith)))

theorem cota_sup (v : Vuelta z h w) (t : iterar d x=iterar e z) :
    ((h:ℝ)+w)*minimo z x≤|J h w x z d e|+((h:ℝ)+w)^2 := by
  obtain ⟨i,j,u,r⟩ := cerca v t
  have s := mul_le_mul_of_nonneg_left
    (show (minimo z x:ℝ)≤gasto x z i j by exact_mod_cast menor u)
    (show 0≤(h:ℝ)+w by positivity)
  rw [lectura] at s
  rw [constante v t u]
  exact s.trans (orden (by positivity) (by positivity) r)

end
end CodexBRedondeoEncuentro
#print axioms CodexBRedondeoEncuentro.cota
#print axioms CodexBRedondeoEncuentro.cerca
#print axioms CodexBRedondeoEncuentro.cota_sup
