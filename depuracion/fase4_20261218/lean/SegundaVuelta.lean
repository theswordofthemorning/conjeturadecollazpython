import SalidasJuntas
import TresCimas

/-!
  Dos fases de −5 tras salir del primer par. La trayectoria de n−1
  sirve como una de las dos visitas a los lados de la cima.
-/
namespace SegundaVuelta
open Salidas Cimas

variable {n k b a x y v X : ℕ}

def H (k : ℕ) := 19+3*k+3

def Sitio (n : ℕ) := iterar 16 n

def Vuelta (n k b : ℕ) : Prop :=
  9*Sitio n+50 = 8^(k+1)*(8*b+2)

def Socio (n : ℕ) := ∃ m, 0 < m ∧ m < n ∧ Reune n m

theorem entrada (hn : n%65536 = 15775) :
    iterar 16 (n-1) = 3*Sitio n+7 ∧
    65536*Sitio n = 177147*n+223259 := by
  obtain ⟨i, rfl⟩ : ∃ i, n=15775+2^16*i := ⟨n/65536, by omega⟩
  unfold Sitio
  rw [show 15775+2^16*i-1=15774+2^16*i by omega,
      (Reinicios.alzar 16 15774 i).1,(Reinicios.alzar 16 15775 i).1,
      show iterar 16 15775=42644 by decide +kernel,
      show iterar 16 15774=127939 by decide +kernel,
      show Reinicios.peso 16 15775=11 by decide +kernel,
      show Reinicios.peso 16 15774=12 by decide +kernel]
  constructor <;> omega

theorem comienzo (h : 9*X+50=8*v) :
    iterar 3 X+5=v ∧ iterar 3 (3*X+7)+10=3*v := by
  have e : X=8*(X/8)+6 := by omega
  generalize X/8=u at e
  subst X
  constructor
  · rw [iterar,paso (4*u+3) (by omega),iterar,paso (6*u+5) (by omega),
        iterar,paso (9*u+8) (by omega),iterar]
    omega
  · rw [iterar,paso (36*u+38) (by omega),iterar,paso (18*u+19) (by omega),
        iterar,paso (27*u+29) (by omega),iterar]
    omega

theorem diez (n q : ℕ) (h : n+10 = 8*q) : iterar 3 n + 10 = 9*q :=
  PuenteFases.traslado 3 n 10 q (by decide) h

theorem viajando (hn : n%65536 = 15775) (hv : Vuelta n k b) :
    iterar (19+3*k) n + 5 = 9^k*(8*b+2) ∧
    iterar (19+3*k) (n-1) + 10 = 3*(9^k*(8*b+2)) := by
  unfold Vuelta at hv
  rw [pow_succ', mul_assoc] at hv
  have h := comienzo hv
  have e : iterar 19 n + 5=8^k*(8*b+2) := by
    rw [show 19=16+3 by rfl, sumar]
    exact h.1
  have f : iterar 19 (n-1) + 10=8^k*(3*(8*b+2)) := by
    rw [show 19=16+3 by rfl, sumar,(entrada hn).1,h.2]
    ring
  rw [sumar,sumar 19 (3*k) (n-1), repetir vuelta5 _ _ _ e,repetir diez _ _ _ f]
  exact ⟨rfl, by ring⟩

theorem salir (hx : x+5=8*a+10) (hy : y+10=3*(8*a+10)) :
    iterar 3 x=3*a+2 ∧ iterar 3 y=9*a+8 := by
  constructor
  · rw [iterar,paso (12*a+8) (by omega),iterar,paso (6*a+4) (by omega),
        iterar,paso (3*a+2) (by omega),iterar]
  · rw [iterar,paso (12*a+10) (by omega),iterar,paso (6*a+5) (by omega),
        iterar,paso (9*a+8) (by omega),iterar]

theorem precio (hn : n%65536 = 15775) (hv : Vuelta n k b)
    (ha : 9^k*(8*b+2) = 8*a+10) :
    8^k*(524288*(8*a+10)) = 9^k*(1594323*n+5286131) := by
  have he : 1594323*n+5286131=65536*(9*Sitio n+50) := by
    have := (entrada hn).2
    omega
  unfold Vuelta at hv
  rw [he,hv,← ha,pow_succ]
  ring

theorem hasta (hn : 15775≤n) (hk : k≤8)
    (he : 8^k*(524288*(8*a+10)) = 9^k*(1594323*n+5286131)) :
    a < n := by
  have hf : 9^k*8^8 ≤ 8^k*9^8 := by
    have h := Nat.mul_le_mul_left (8^k*9^k) (Nat.pow_le_pow_left (by decide : 8≤9) (8-k))
    calc
      _ = 8^k*9^k*8^(8-k) := by
        rw [mul_right_comm,← pow_add, Nat.add_sub_of_le hk,mul_comm]
      _ ≤ _ := h
      _ = _ := by rw [mul_assoc,← pow_add, Nat.add_sub_of_le hk]
  have h := Nat.mul_le_mul_right (1594323*n+5286131) hf
  rw [mul_right_comm,← he,mul_assoc,mul_assoc (8^k) (9^8)] at h
  have hj := Nat.le_of_mul_le_mul_left h (by positivity)
  omega

theorem desde (hn : 15775≤n) (hk : 9≤k)
    (he : 8^k*(524288*(8*a+10)) = 9^k*(1594323*n+5286131)) :
    n < a := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add,pow_add, mul_comm (8^9),mul_comm (9^9),mul_assoc,mul_assoc] at he
  have hi := Nat.mul_le_mul_right (9^9*(1594323*n+5286131))
    (Nat.pow_le_pow_left (by decide : 8≤9) i)
  rw [←he] at hi
  have hj := Nat.le_of_mul_le_mul_left hi (by positivity)
  omega

theorem factorizacion (k : ℕ) : ∃ c : ℕ, 9^k=8*c+1 := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨9*c+1,by rw [pow_succ,hc];omega⟩

theorem segunda (hn : n%65536 = 15775) (hv : Vuelta n k b) :
    ∃ a, 9^k*(8*b+2)=8*a+10 ∧ 0<a ∧
      iterar (H k) n=3*a+2 ∧ iterar (H k) (n-1)=9*a+8 ∧
      (k≤8 → a<n) ∧ (9≤k → n<a) := by
  obtain ⟨h1,h2⟩ := viajando hn hv
  have hd : 15775≤n := by omega
  have h3 : 8^k*(9*Sitio n+50) ≤ 8*(8^k*(9^k*(8*b+2))) := by
    have hi := Nat.mul_le_mul_left (8^k*8*(8*b+2)) (Nat.pow_le_pow_left (by decide : 8≤9) k)
    unfold Vuelta at hv
    rw [hv,pow_succ]
    linarith only [hi]
  rw [mul_left_comm 8 (8^k)] at h3
  have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
  have h5 := (entrada hn).2
  obtain ⟨c,hc⟩ := factorizacion k
  have h6 : 9^k*(8*b+2)=8*(9^k*b+2*c)+2 := by rw [hc];ring
  obtain ⟨a,ha,hp⟩ : ∃ a, 9^k*(8*b+2)=8*a+10 ∧ 0<a :=
    ⟨9^k*b+2*c-1,by omega, by omega⟩
  rw [ha] at h1 h2
  have hs := salir h1 h2
  have he := precio hn hv ha
  refine ⟨a,ha,hp,?_,?_,fun hk => hasta hd hk he,fun hk => desde hd hk he⟩
  · rw [H,sumar]
    exact hs.1
  · rw [H,sumar]
    exact hs.2

theorem nueve (hn : n%65536 = 15775) (hv : Vuelta n k b) (hk : k≤8) :
    Socio n := by
  obtain ⟨a,_,hp,hx,hy,hl,_⟩ := segunda hn hv
  obtain ⟨s,q,hq,hi⟩ := quita (show 0<a+1 by omega)
  rcases alterna a (3*a+2) (9*a+8) s q hq (by omega) (by omega) hi with h|h
  · exact ⟨a,hp,hl hk,lleva hx (show iterar 0 a=a by rfl) _ h⟩
  · exact ⟨n-1,by omega,by omega,lleva hx hy _ h⟩

#print axioms entrada
#print axioms segunda
#print axioms nueve
end SegundaVuelta
