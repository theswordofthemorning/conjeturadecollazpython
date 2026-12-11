import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace VicunasMenores

def T (m : ℕ) := if m % 2 = 0 then m / 2 else (3*m + 1) / 2

def traza : ℕ → ℕ → List ℕ
  | 0, m => [m]
  | j+1, m => m :: traza j (T m)

/-- Los dos caminos con pendientes distintas se encuentran en seis pasos y uno. -/
theorem encuentro (k : ℕ) :
    54*k+13 < 64*k+15 ∧
    traza 6 (64*k+15) =
      [64*k+15, 96*k+23, 144*k+35, 216*k+53, 324*k+80, 162*k+40, 81*k+20] ∧
    T (54*k+13) = 81*k+20 ∧
    (∀ y ∈ (traza 6 (64*k+15)).tail, 64*k+15 < y) := by
  have h₁ : T (64*k+15) = 96*k+23 := by unfold T; split <;> omega
  have h₂ : T (96*k+23) = 144*k+35 := by unfold T; split <;> omega
  have h₃ : T (144*k+35) = 216*k+53 := by unfold T; split <;> omega
  have h₄ : T (216*k+53) = 324*k+80 := by unfold T; split <;> omega
  have h₅ : T (324*k+80) = 162*k+40 := by unfold T; split <;> omega
  have h₆ : T (162*k+40) = 81*k+20 := by unfold T; split <;> omega
  have h₇ : T (54*k+13) = 81*k+20 := by unfold T; split <;> omega
  simp only [traza, h₁, h₂, h₃, h₄, h₅, h₆, h₇, List.tail_cons,
    List.mem_cons, List.not_mem_nil, or_false, true_and]
  constructor
  · omega
  · intro y hy
    omega

/-- Iterado del atajo y número de impares de su prefijo. -/
def I : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => I n (T x)

def S : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x%2 + S n (T x)

theorem paso_exacto (x : ℕ) : 2*T x = 3^(x%2)*x + x%2 := by
  rcases (show x%2=0 ∨ x%2=1 by omega) with h | h <;> simp [h,T] <;> omega

theorem impares_le (n x : ℕ) : S n x ≤ n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simpa only [S] using (show x%2+S n (T x)≤n+1 by have := ih (T x); omega)

/-- Al quitar la pendiente del iterado, el aditivo está entre cero y 3^n−2^n. -/
theorem aditivo (n x : ℕ) :
    3^(S n x)*x ≤ 2^n*I n x ∧ 2^n*(I n x+1) ≤ 3^(S n x)*x+3^n := by
  induction n generalizing x with
  | zero => simp [S,I]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih (T x)
    have he := paso_exacto x
    have hm : 3^(S n (T x)) ≤ 3^n :=
      Nat.pow_le_pow_right (by decide) (impares_le n (T x))
    simp only [S,I,pow_add,pow_succ]
    constructor
    · calc
        3^(x%2)*3^(S n (T x))*x ≤
            3^(S n (T x))*(3^(x%2)*x+x%2) := by
              nlinarith only [Nat.zero_le (3^(S n (T x))*(x%2))]
        _ = 2*(3^(S n (T x))*T x) := by rw [←he]; ring
        _ ≤ _ := by simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left 2 hl
    · have aux := Nat.mul_le_mul_left 2 hu
      have id : 2*(3^(S n (T x))*T x) =
          3^(S n (T x))*(3^(x%2)*x+x%2) := by rw [←he]; ring
      rcases (show x%2=0 ∨ x%2=1 by omega) with h | h <;>
        simp only [h,pow_zero,pow_one,one_mul,add_zero] at * <;>
        nlinarith only [aux,id,hm,Nat.zero_le (3^n)]

/-- Cada paso consume un factor de dos del techo inicial estricto. -/
theorem techo (r a u : ℕ) (h : a < 2^r*u) :
    I r a < 3^(S r a)*u := by
  induction r generalizing a u with
  | zero => simpa [I,S] using h
  | succ r ih =>
    have he := paso_exacto a
    have h' : T a < 2^r*(3^(a%2)*u) := by
      rw [pow_succ] at h
      rcases (show a%2=0 ∨ a%2=1 by omega) with h₀ | h₀ <;>
        simp only [h₀,pow_zero,pow_one,one_mul,add_zero] at * <;>
        nlinarith only [he,h]
    simpa only [I,S,pow_add,mul_comm,mul_left_comm,mul_assoc] using ih (T a) _ h'

theorem pares_al_inicio (r u : ℕ) : S r (2^r*u) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have he : 2^(r+1)*u=2*(2^r*u) := by rw [pow_succ]; ring
    simpa [S,he,T] using ih

theorem dividir (r j a : ℕ) :
    I (r+j) a = I j (I r a) ∧ S (r+j) a = S r a+S j (I r a) := by
  induction r generalizing a with
  | zero => simp [I,S]
  | succ r ih =>
    rw [Nat.succ_add]
    obtain ⟨hi,hs⟩ := ih (T a)
    simp [I,S,hi,hs,Nat.add_assoc]

theorem racha (j m : ℕ) (h : S j m=j) : 2^j*(I j m+1)=3^j*(m+1) := by
  induction j generalizing m with
  | zero => simp [I]
  | succ j ih =>
    change m%2+S j (T m)=j+1 at h
    have hi := impares_le j (T m)
    have hp : m%2=1 := by omega
    have hr := ih (T m) (by omega)
    have he : 2*(T m+1)=3*(m+1) := by have he := paso_exacto m; simp [hp] at he; omega
    simp only [I,pow_succ]
    calc
      _ = 2*(2^j*(I j (T m)+1)) := by ring
      _ = 3^j*(2*(T m+1)) := by rw [hr]; ring
      _ = _ := by rw [he]; ring

/-- Se corta el camino testigo a j pasos del final de la subida de m. -/
theorem obstruccion (r j a m u : ℕ) (ha : a<m)
    (hr : S j m=j) (hs : j<S (r+j) a)
    (hd : m=3^(S (r+j) a-j)*u) :
    I (r+j) a ≠ I j m := by
  intro h
  let z := I r a
  let p := S r a
  let q := S j z
  let s := S (r+j) a
  let v := s-j
  have htotal : p+q=s := (dividir r j a).2.symm
  have hsum : j+v=s := by dsimp [v,s]; omega
  have hp : 0<p := by have hq := impares_le j z; change j<s at hs; omega
  have hprod : 3^p * 3^q = 3^j * 3^v := by rw [←pow_add,←pow_add,htotal,hsum]
  have hzp : 3^p*u ≤ z := by
    have hu := (aditivo j z).2
    have hseg : I j z=I j m := (dividir r j a).1.symm.trans h
    rw [hseg,racha j m hr] at hu
    change 3^j*(m+1) ≤ 3^q*z+3^j at hu
    have h1 : 3^j*m ≤ 3^q*z := by nlinarith only [hu]
    change m=3^v*u at hd
    rw [hd,←mul_assoc,←hprod] at h1
    have he : 3^q*(3^p*u)≤3^q*z := by simpa only [mul_left_comm,mul_comm,mul_assoc] using h1
    exact Nat.le_of_mul_le_mul_left he (by positivity)
  have hbig : 2^r*u<a := by
    rcases lt_trichotomy a (2^r*u) with ht | he | hg
    · exact False.elim (Nat.not_lt_of_ge hzp (techo r a u ht))
    · have he' : p=0 := by dsimp [p]; rw [he,pares_al_inicio]
      omega
    · exact hg
  have hinf := (aditivo (r+j) a).1
  change 3^s*a≤2^(r+j)*I (r+j) a at hinf
  rw [h,pow_add] at hinf
  have hy := racha j m hr
  have he' : 3^s*(2^r*u)+3^s ≤ 2^r*(2^j*I j m) := by
    calc
      _ = 3^s*(2^r*u+1) := by ring
      _ ≤ 3^s*a := Nat.mul_le_mul_left _ hbig
      _ ≤ _ := by simpa only [mul_assoc] using hinf
  have mid : 3^s*(2^r*u)=2^r*(3^j*m) := by
    change m=3^v*u at hd
    rw [hd,←hsum,pow_add]; ring
  rw [mid] at he'
  have hlt : 3^s < 2^r*3^j := by
    have hmul := congrArg (fun w : ℕ => 2^r*w) hy
    have hpos : 0<2^r*2^j := by positivity
    nlinarith only [hpos,hmul,he']
  have rem : 3^v<2^r := by
    rw [←hsum,pow_add,mul_comm (2^r)] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  change m=3^v*u at hd
  have := Nat.mul_le_mul_right u (Nat.le_of_lt rem)
  omega


theorem crecimiento (n x : ℕ) : 2^(S n x)*(I n x+1) ≤ 3^(S n x)*(x+1) := by
  induction n generalizing x with
  | zero => simp [I,S]
  | succ n ih =>
    have hpaso : 2^(x%2)*(T x+1)≤3^(x%2)*(x+1) := by
      have he := paso_exacto x
      rcases (show x%2=0 ∨ x%2=1 by omega) with h | h <;> simp [h] at * <;> omega
    simp only [S,I,pow_add]
    calc
      _ = 2^(x%2)*(2^(S n (T x))*(I n (T x)+1)) := by ring
      _ ≤ 2^(x%2)*(3^(S n (T x))*(T x+1)) := Nat.mul_le_mul_left _ (ih (T x))
      _ = 3^(S n (T x))*(2^(x%2)*(T x+1)) := by ring
      _ ≤ 3^(S n (T x))*(3^(x%2)*(x+1)) := Nat.mul_le_mul_left _ hpaso
      _ = _ := by ring

theorem mas_impares (l j a m : ℕ) (ha : a<m) (hr : S j m=j)
    (h : I l a=I j m) : j<S l a := by
  by_contra! hle
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle
  have hg := crecimiento l a
  rw [h] at hg
  have hpow : 2^k≤3^k := Nat.pow_le_pow_left (by decide) k
  have hm : 2^j*(I j m+1)≤3^j*(a+1) := by
    calc
      _ = 2^k*(2^(S l a)*(I j m+1)) := by nth_rw 1 [hk]; rw [pow_add]; ring
      _ ≤ 2^k*(3^(S l a)*(a+1)) := Nat.mul_le_mul_left _ hg
      _ ≤ 3^k*(3^(S l a)*(a+1)) := Nat.mul_le_mul_right _ hpow
      _ = _ := by rw [hk,pow_add]; ring
  rw [racha j m hr] at hm
  have := Nat.le_of_mul_le_mul_left hm (by positivity)
  omega

/-- Si 3^v divide a m, el testigo gasta al menos j+v+1 impares. -/
theorem presupuesto_necesario (l j a m v : ℕ) (ha : a<m) (hr : S j m=j)
    (hm : 3^v ∣ m) (h : I l a=I j m) : j+v<S l a := by
  have hs := mas_impares l j a m ha hr h
  have hl := impares_le l a
  have ajuste : (l-j)+j=l := by omega
  by_contra! hle
  have hdiv : 3^(S l a-j) ∣ 3^v := pow_dvd_pow 3 (by omega)
  obtain ⟨u,hu⟩ := dvd_trans hdiv hm
  have hno := obstruccion (l-j) j a m u ha hr (by simpa [ajuste] using hs)
      (by simpa [ajuste] using hu)
  apply hno
  simpa [ajuste] using h

end VicunasMenores

#print axioms VicunasMenores.encuentro
#print axioms VicunasMenores.presupuesto_necesario
