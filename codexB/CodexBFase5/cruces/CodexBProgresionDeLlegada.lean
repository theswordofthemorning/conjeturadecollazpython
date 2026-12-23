import CodexBPotenciasConOtroModulo

/- Codex B · Vicuñas 507–508. La imagen de una progresión
   contiene otras progresiones al elegir una paridad. Se guardan
   por separado los factores coprimos con seis. -/
namespace CodexBProgresionDeLlegada
open Salidas (iterar T sumar)
open Reinicios (peso alzar)
attribute [local irreducible] T iterar peso
variable {x M a k q j : ℕ}
set_option maxHeartbeats 1300000

def Abre (x M q a k : ℕ) :=
  ∃ j, ∀ n, ∃ t, iterar j (x+M*t)=a+3^k*q*n

theorem inicio (x d h q : ℕ) :
    Abre x (2^d*(3^h*q)) q (iterar d x) (peso d x+h) := by
  refine ⟨d,fun n=>⟨n,?_⟩⟩
  rw [mul_assoc,(alzar _ _ _).1,pow_add]
  ring

theorem elige (o : Nat.Coprime 2 q) (a k : ℕ) (e : ℕ) (p : e≤1) :
    ∃ b, (a+3^k*q*b)%2=e := by
  have r := Nat.coprime_two_left.mp (((by decide : Nat.Coprime 2 3).pow_right k).mul_right o)
  obtain ⟨d,f⟩ := r
  by_cases h : a%2=e
  · exact ⟨0,by simpa using h⟩
  exact ⟨1,by rw [mul_one,f];omega⟩

theorem par (o : Nat.Coprime 2 q) (p : Abre x M q a k) :
    ∃ v, Abre x M q v k ∧ 2*v ≡ a [MOD q] := by
  obtain ⟨j,h⟩ := p
  obtain ⟨b,e⟩ := elige o a k 0 (by decide)
  let v := (a+3^k*q*b)/2
  have f : 2*v=a+3^k*q*b := by unfold v;omega
  refine ⟨v,⟨j+1,?_⟩,?_⟩
  · intro n
    obtain ⟨t,g⟩ := h (b+2*n)
    refine ⟨t,?_⟩
    rw [CodexBVisita.paso,g,
      show a+3^k*q*(b+2*n)=2*(v+3^k*q*n) by rw [mul_add 2 v,f];ring,
      T,ite_eq_left (by omega)]
    omega
  rw [f,show 3^k*q*b=q*(3^k*b) by ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem impar (o : Nat.Coprime 2 q) (p : Abre x M q a k) :
    ∃ v, Abre x M q v (k+1) ∧ 2*v ≡ 3*a+1 [MOD q] ∧ ∃ z, 2*(v+1)=3*(a+1)+3*3^k*z := by
  obtain ⟨j,h⟩ := p
  obtain ⟨b,e⟩ := elige o a k 1 (by decide)
  let v := (3*(a+3^k*q*b)+1)/2
  have f : 2*v=3*(a+3^k*q*b)+1 := by unfold v;omega
  refine ⟨v,⟨j+1,?_⟩,?_,?_⟩
  · intro n
    obtain ⟨t,g⟩ := h (b+2*n)
    refine ⟨t,?_⟩
    rw [CodexBVisita.paso,g,T,ite_eq_right
      (by rw [mul_add (3^k*q),←add_assoc,show 3^k*q*(2*n)=2*(3^k*q*n) by ring];omega),
      show 3*(a+3^k*q*(b+2*n))+1=2*(v+3^(k+1)*q*n) by rw [mul_add 2 v,f,pow_succ];ring]
    omega
  · rw [f,show 3*(a+3^k*q*b)+1=3*a+1+q*(3*3^k*b) by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  exact ⟨q*b,by rw [Nat.mul_succ,f];ring⟩

theorem consecutivo (o : Nat.Coprime 2 q) (p : Abre x M q a k)
    (u : j≤k) (r : 3^j∣a+1) :
    ∃ v, Abre x M q v (k+1) ∧ 2*v ≡ 3*a+1 [MOD q] ∧ 3^(j+1)∣v+1 := by
  obtain ⟨v,h,c,z,t⟩ := impar o p
  refine ⟨v,h,c,?_⟩
  have d := Nat.mul_dvd_mul (dvd_refl 3) (Nat.pow_dvd_pow 3 u)
  have f := Nat.mul_dvd_mul (dvd_refl 3) r
  have A := dvd_add f (dvd_mul_of_dvd_left d z)
  rw [←t,←pow_succ'] at A
  exact ((((by decide : Nat.Coprime 3 2).pow_left (j+1))).dvd_mul_left).mp A

end CodexBProgresionDeLlegada
#print axioms CodexBProgresionDeLlegada.inicio
#print axioms CodexBProgresionDeLlegada.par
#print axioms CodexBProgresionDeLlegada.impar
#print axioms CodexBProgresionDeLlegada.consecutivo
