import EncuentroElegido

/-!
  La misma elección binaria sirve para todos los restos que pasen las
  desigualdades finitas de Cabecera. Se evita cualquier dependencia
  entre cifras binarias y ternarias de un parámetro ya fijado.
-/
namespace SegundaVuelta
open Salidas Reinicios

variable {r d n t k s f : ℕ}

/-- Resolver una ecuación módulo 2^m con diferencia no negativa. -/
theorem seleccionar (a c z m : ℕ) (ha : a%2=1) :
    ∃ u p : ℕ, 0<u ∧ c+a*u=z+2^m*p := by
  induction m with
  | zero =>
    have hi := Nat.mul_le_mul_right (z+1) (show 1≤a by omega)
    rw [one_mul] at hi
    exact ⟨z+1,c+a*(z+1)-z,by omega,by rw [pow_zero,one_mul];omega⟩
  | succ m ih =>
    obtain ⟨u,p,hu,e⟩ := ih
    rcases Nat.mod_two_eq_zero_or_one p with hp|hp
    · refine ⟨u,p/2,hu,?_⟩
      rw [pow_succ,mul_assoc,show 2*(p/2)=p by omega,e]
    · refine ⟨u+2^m,(p+a)/2,by positivity,?_⟩
      rw [mul_add,←add_assoc,e,pow_succ,mul_assoc (2^m),show 2*((p+a)/2)=p+a by omega]
      ring

def avance (r : ℕ) := 3^(peso 16 r+2)

/-- Comparaciones finitas en el extremo y en las pendientes. -/
def Cabecera (r d : ℕ) : Prop :=
  (∀ i≤16, r≤iterar i r ∧ 2^i≤3^peso i r) ∧
  2^d*(2*r) ≤ iterar 16 r ∧ iterar 16 r + 2^d*5 < 2^d*(4*r) ∧
  2^d*(2*589824) ≤ avance r ∧ avance r < 2^d*(4*589824)

theorem fase (r t : ℕ) :
    iterar 16 (r+589824*t)=iterar 16 r + avance r*t := by
  rw [show r+589824*t=r+2^16*(9*t) by ring,(alzar 16 r (9*t)).1]
  unfold avance
  rw [pow_add,mul_assoc]
  rfl

theorem precioCiudad (hc : Cabecera r d) (t : ℕ) :
    let n := r+589824*t
    Alta n n 16 ∧ 2^d*(2*n)≤iterar 16 n ∧ iterar 16 n+2^d*5 < 2^d*(4*n) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hc
  dsimp
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := h0 i hi
    let y := 2^(16-i)*(9*t)
    have e : 589824*t=2^i*y := by
      unfold y
      rw [←mul_assoc,←pow_add,show i+(16-i)=16 by omega]
      ring
    rw [e,(alzar i r y).1]
    exact Nat.add_le_add a (Nat.mul_le_mul_right y b)
  · rw [fase]
    have g1 := Nat.mul_le_mul_right t h3
    have g2 := Nat.mul_le_mul_right t (le_of_lt h4)
    constructor
    · calc 2^d*(2*(r+589824*t)) = 2^d*(2*r)+2^d*(2*589824)*t := by ring
           _ ≤ _ := Nat.add_le_add h1 g1
    · calc iterar 16 r + avance r*t + 2^d*5 = (iterar 16 r+2^d*5)+avance r*t := by ring
           _ < 2^d*(4*r) + 2^d*(4*589824)*t := Nat.add_lt_add_of_lt_of_le h2 g2
           _ = _ := by ring

def periodo (d k s : ℕ) := 2^(d+3*k+s+7)

theorem separar (d k s : ℕ) : periodo d k s=2^d*(8^k*2)*2^(s+6) := by
  unfold periodo
  rw [show d+3*k+s+7=d+(3*k+1)+(s+6) by omega,pow_add,pow_add (2:ℕ) d,
      pow_succ,pow_mul]
  rfl

/-- Las dos ecuaciones afines. El origen t₀ no tiene por qué ser el mínimo. -/
theorem indices (r d k s f : ℕ) (hf : f=1 ∨ f=3) :
    ∃ t₀ : ℕ, ∀ i : ℕ,
    let t := t₀+periodo d k s*i
    ∃ u v q x : ℕ, 0<u ∧
       iterar 16 (r+589824*t)=2^d*x ∧ x+5=8^k*(2*u) ∧
       9^k*u=16*v+13 ∧ v+1=2^s*q ∧ q%4=f := by
  have h9 : 9^k%2=1 := by rw [Nat.pow_mod];simp
  have ha : avance r%2=1 := by unfold avance;rw [Nat.pow_mod];simp
  obtain ⟨u₀,p,hu,hp⟩ := seleccionar (9^k) 3 (16*2^s*f) (s+6) h9
  obtain ⟨t₀,z,_,hz⟩ := seleccionar (avance r) (iterar 16 r+2^d*5)
    (2^d*(8^k*2)*u₀) (d+3*k+s+7) ha
  refine ⟨t₀,?_⟩
  intro i
  let t := t₀+periodo d k s*i
  let b := z+avance r*i
  let u := u₀+2^(s+6)*b
  let q := f+4*(p+9^k*b)
  have h1 : 9^k*u+3=16*(2^s*q) := by
    unfold u q
    rw [pow_add (2:ℕ) s 6] at hp ⊢
    rw [mul_add,add_right_comm,add_comm (9^k*u₀),hp]
    ring
  have h2 : iterar 16 (r+589824*t)+2^d*5=2^d*(8^k*(2*u)) := by
    change iterar 16 r+2^d*5+avance r*t₀=2^d*(8^k*2)*u₀+periodo d k s*z at hz
    rw [fase]
    unfold t u b
    calc
      _ = iterar 16 r+2^d*5+avance r*t₀+avance r*(periodo d k s*i) := by ring
      _ = _ := by rw [hz,separar];ring
  have hi : 5≤8^k*(2*u) := by
    have he : 2^d*5≤2^d*(8^k*(2*u)) := by omega
    exact Nat.le_of_mul_le_mul_left he (by positivity)
  refine ⟨u,2^s*q-1,q,8^k*(2*u)-5,by unfold u;omega,?_,by omega,by omega,by omega,?_⟩
  · have h3 := congrArg (fun y => y - 2^d*5) h2
    rw [Nat.mul_sub]
    simpa only [Nat.add_sub_cancel] using h3
  · unfold q;omega

#print axioms precioCiudad
#print axioms indices
end SegundaVuelta
