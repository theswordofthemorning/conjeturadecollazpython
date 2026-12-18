import OptimaSeis

/-! El primer representante ya respeta la comparación por pendientes.
El error no depende de cuántos impares tenga la racha. -/
namespace RedondeoSeis
open Salidas Reinicios FechaImpar IdentidadBase
open RelojSeis BandaImpar
set_option maxHeartbeats 16000000

variable {j m l v d k z c q : Nat}

theorem cota (h : j=peso j m+d) :
    2^j*(iterar j m+1)≤3^peso j m*(m+2^d) := by
  induction j generalizing m d with
  | zero =>
    rw [peso] at h
    rw [show d=0 by omega]
    simp [peso,iterar]
  | succ j ih =>
    rw [peso] at h
    rw [iterar,peso,Nat.pow_succ,Nat.pow_add,Nat.mul_right_comm (2^j) 2]
    rcases Nat.mod_two_eq_zero_or_one m with e|e
    · have := CuatroImpares.cota_peso j (T m)
      obtain ⟨u,rfl⟩ : ∃ u, d=u+1 := ⟨d-1,by omega⟩
      have a : 2*T m=m := by unfold T; rw [if_pos e]; omega
      apply Nat.le_trans (Nat.mul_le_mul_right 2 (ih (m:=T m) (d:=u) (by omega)))
      rw [e,Nat.pow_zero,Nat.one_mul,Nat.pow_succ,Nat.mul_assoc,Nat.add_mul,
        Nat.mul_comm (T m),a]
      exact Nat.le_refl _
    have a : 2*T m=3*m+1 := by unfold T; rw [if_neg (by omega)]; omega
    have b : (T m+2^d)*2 ≤ 3*(m+2^d) := by
      have := Nat.pow_pos (n:=d) (by decide : 0<2)
      omega
    apply Nat.le_trans (Nat.mul_le_mul_right 2 (ih (m:=T m) (d:=d) (by omega)))
    rw [e,Nat.pow_one,Nat.mul_assoc,Nat.mul_comm 3 (3^_),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ b

theorem extremos (e : Todo l (3*Z k+2) (iterar (l+(v+d)) m))
    (p : peso (l+(v+d)) m=l+v) :
    3^v*m<2^(v+d)*(3*Z k+2+1) ∧
    2^(v+d)*(3*Z k+2+1) ≤ 3^v*(m+2^d) := by
  have a := Precio.inferior (l+(v+d)) m
  have b := cota (d:=d) (j:=l+(v+d)) (m:=m) (by omega)
  have t : 2^(l+(v+d))*(iterar (l+(v+d)) m+1) =
      3^l*(2^(v+d)*(3*Z k+2+1)) := by
    rw [Nat.pow_add,Nat.mul_right_comm, e]
    ac_rfl
  have u : 2^(l+(v+d))*iterar (l+(v+d)) m<2^(l+(v+d))*(iterar (l+(v+d)) m+1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
  rw [p,Nat.pow_add,Nat.mul_assoc] at a
  rw [p,t,Nat.pow_add 3,Nat.mul_assoc (3^l) (3^v)] at b
  rw [t] at u
  exact ⟨Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt a u),
    Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by decide))⟩

def cero := 1076885558738335
def A := 3206175906594816
def X := 5601506796893237
def extra (q : Nat) := (A*3^q).log2-(34+q)
def sirve (q : Nat) : Bool :=
  let v := 34+q
  let c := extra q
  decide (2^(v+c)<A*3^q ∧ A*3^q<2^(v+c+1) ∧
    2^(v+c)*(X+1)<3^v*cero ∧
    3^v*(cero+2^(c+1))≤2^(v+c+1)*(X+1))

def todos : Nat → Bool
  | 0 => true
  | i+1 => sirve (i+1) && todos i

theorem bueno : todos 51=true := by decide +kernel

theorem buscar (u : 1≤q) (v : q≤51) : sirve q=true := by
  suffices ∀ i, todos i=true → q≤i → sirve q=true from this 51 bueno v
  intro i
  induction i with
  | zero => omega
  | succ i ih =>
    rw [todos,Bool.and_eq_true]
    intro h hi
    by_cases a : q=i+1
    · rw [a]
      exact h.1
    exact ih h.2 (by omega)

end RedondeoSeis
#print axioms RedondeoSeis.cota
#print axioms RedondeoSeis.bueno

namespace RedondeoSeis
open Salidas Reinicios FechaImpar IdentidadBase
open RelojSeis BandaImpar
set_option maxHeartbeats 16000000
variable {q l m k j e b d : Nat}

theorem alto_todos (a : 3^q*(b+2^e)≤2^(q+e)*j) (t : e≤d) :
    3^q*(b+2^d)≤2^(q+d)*j := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le t
  clear t
  induction u with
  | zero => exact a
  | succ u ih =>
    rw [Nat.add_succ,Nat.add_succ,Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm (2^_) 2]
    apply Nat.le_trans _ (Nat.mul_le_mul_right 2 ih)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

theorem origen (k : Nat) :
    3*Z k+2+1=X+1+3^34*k ∧ n (P k)=cero+A*k := by
  unfold Z X n P cero A
  omega

theorem corte (k : Nat) (u : 1≤q) (v : q≤51) :
    let b := extra q
    2^(34+q+b)*(3*Z k+2+1)<3^(34+q)*n (P k) ∧
    3^(34+q)*(n (P k)+2^(b+1))≤2^(34+q+(b+1))*(3*Z k+2+1) := by
  have t := buscar u v
  simp only [sirve,decide_eq_true_eq] at t
  obtain ⟨a,b,f,g⟩ := t
  obtain ⟨s,h⟩ := origen k
  dsimp only
  have eq : 3^(34+q)*A = 3^34*(A*3^q) := by rw [Nat.pow_add]; ac_rfl
  rw [s,h]
  constructor
  · rw [Nat.mul_add,Nat.mul_add (3^_) cero,← Nat.mul_assoc (3^_),eq,
      Nat.mul_left_comm (2^_) (3^34),Nat.mul_assoc (3^34)]
    apply Nat.add_lt_add_of_lt_of_le f
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt a))
  rw [Nat.add_right_comm cero,Nat.mul_add,Nat.mul_add (2^_),← Nat.mul_assoc (3^_) A,eq,
      Nat.mul_left_comm (2^_) (3^34),Nat.mul_assoc (3^34)]
  exact Nat.add_le_add g (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt b)))

theorem exacto (w : Todo l (3*Z k+2) (iterar j m)) (p : peso j m=l+(34+q))
    (pos : 1≤q) (lim : q≤51) :
    m<n (P k) ↔ j≤l+(34+q+extra q) := by
  have t := CuatroImpares.cota_peso j m
  obtain ⟨d,rfl⟩ : ∃ d, j=l+(34+q+d) := ⟨j-peso j m,by omega⟩
  have r := extremos w p
  have s := corte k pos lim
  constructor
  · intro z
    by_cases bad : d≤extra q
    · omega
    have b := alto_todos s.2 (show extra q+1≤d by omega)
    have a := Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right z (2^d))
      (Nat.pow_pos (n:=34+q) (by decide : 0<3))
    omega
  intro z
  have a := Nat.mul_le_mul_right (3*Z k+2+1)
    (Nat.pow_le_pow_right (by decide : 0<2) (show 34+q+d≤34+q+extra q by omega))
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_trans r.1 (Nat.lt_of_le_of_lt a s.1))

end RedondeoSeis
#print axioms RedondeoSeis.exacto
