import VicunasMenores

namespace VicunasMenores

theorem traslado_uno (x q : ℕ) : T (x+2*q)=T x+3^(x%2)*q := by
  have hp : (x+2*q)%2=x%2 := by omega
  have h := paso_exacto (x+2*q)
  rw [hp] at h
  have he := paso_exacto x
  rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;>
    simp only [e,pow_zero,pow_one,one_mul,add_zero] at * <;> omega

/-- Dos semillas que difieren en 2^l u comparten la palabra entera. -/
theorem traslado (l x u : ℕ) :
    I l (x+2^l*u)=I l x+3^(S l x)*u ∧ S l (x+2^l*u)=S l x := by
  induction l generalizing x u with
  | zero => simp [I,S]
  | succ l ih =>
    have hp : 2^(l+1)*u=2*(2^l*u) := by rw [pow_succ]; ring
    have he : (x+2*(2^l*u))%2=x%2 := by omega
    have ha : 3^(x%2)*(2^l*u)=2^l*(3^(x%2)*u) := by ring
    obtain ⟨h₁,h₂⟩ := ih (T x) (3^(x%2)*u)
    simp only [I,S]
    rw [hp,he,traslado_uno,ha,h₁,h₂,pow_add]
    exact ⟨by ring,rfl⟩

theorem cero_fijo (l : ℕ) : I l 0=0 := by
  induction l with
  | zero => rfl
  | succ l ih => simpa [I,T] using ih

/-- Al cortar al quedar n impares, la trayectoria auxiliar acaba exactamente en uno. -/
theorem corte_llegada (l a u n : ℕ) (hs : S l a=n) (hy : I l a=3^n*u+1) :
    ∃ z : ℕ, 0<z ∧ a=z+2^l*u ∧ I l z=1 ∧ S l z=n := by
  have hg : 2^l*u≤a := by
    by_contra! h
    have hh := techo l a u h
    rw [hs,hy] at hh
    omega
  let z := a-2^l*u
  have hz : a=z+2^l*u := by dsimp [z]; omega
  obtain ⟨hi,hp⟩ := traslado l z u
  rw [←hz,hs] at hp
  rw [←hz,hy,←hp] at hi
  have h1 : I l z=1 := by omega
  refine ⟨z,?_,hz,h1,hp.symm⟩
  by_contra! h
  have hz0 : z=0 := by omega
  rw [hz0,cero_fijo] at h1
  contradiction

theorem costo_estricto (l d v u z : ℕ)
    (h : 2^d*(z+2^l*u+1)≤3^d*(3^v*u)) :
    2^(l+d)<3^(v+d) := by
  have h₁ : 2^(l+d)*u < 3^(v+d)*u := by
    rw [pow_add, pow_add]
    have hpos : 0<2^d := by positivity
    nlinarith only [h,hpos,Nat.zero_le (2^d*z)]
  exact Nat.lt_of_mul_lt_mul_right h₁

theorem racha_construida (d k : ℕ) (hk : 0<k) :
    I d (2^d*k-1)=3^d*k-1 ∧ S d (2^d*k-1)=d := by
  induction d generalizing k with
  | zero => simp [I,S]
  | succ d ih =>
    have hpos : 0<2^d*k := by positivity
    have hmul : 2^(d+1)*k=2*(2^d*k) := by rw [pow_succ]; ring
    have par : (2^(d+1)*k-1)%2=1 := by rw [hmul]; omega
    have hT : T (2^(d+1)*k-1) = 2^d*(3*k)-1 := by
      have he := paso_exacto (2^(d+1)*k-1)
      rw [par,pow_one,hmul] at he
      rw [hmul,show 2^d*(3*k)=3*(2^d*k) by ring]
      omega
    obtain ⟨hi,hs⟩ := ih (3*k) (by omega)
    simp only [I,S]
    rw [hT,par,hi,hs,pow_succ]
    exact ⟨by rw [mul_assoc], by omega⟩

/-- Una rampa que termina en dos divisiones se reúne con la semilla (m−1)/2. -/
theorem encuentro_mitad (k u v : ℕ) (hu : 0<u) (h : 3^k*u=4*v+3) :
    I ((k+1)+2) (2^(k+1)*u-1) = 3*v+2 ∧
    I (k+2) (2^k*u-1) = 3*v+2 := by
  have ha := (racha_construida k u hu).1
  have hm := (racha_construida (k+1) u hu).1
  have hmul : 3^(k+1)*u=12*v+9 := by
    rw [pow_succ,show 3^k*3*u=3*(3^k*u) by ring,h]
    ring
  rw [(dividir (k+1) 2 _).1,(dividir k 2 _).1,hm,ha,hmul,h]
  have h₁ : T (12*v+9-1)=6*v+4 := by unfold T; split <;> omega
  have h₂ : T (6*v+4)=3*v+2 := by unfold T; split <;> omega
  have h₃ : T (4*v+3-1)=2*v+1 := by unfold T; split <;> omega
  have h₄ : T (2*v+1)=3*v+2 := by unfold T; split <;> omega
  simp only [I,h₁,h₂,h₃,h₄,true_and]

end VicunasMenores

#print axioms VicunasMenores.traslado
#print axioms VicunasMenores.corte_llegada
#print axioms VicunasMenores.costo_estricto
#print axioms VicunasMenores.racha_construida

#print axioms VicunasMenores.encuentro_mitad
