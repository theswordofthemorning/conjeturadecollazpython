/- Una cota de longitud proporcional al número de bits. Los pasos
   de bajadas y los de T se cuentan por separado. -/
import ReconstruccionHojas
namespace PlazoHojas
open Salidas VecinasPrefijo TerminalesHuella
open SelectorFinal (Vertical)
variable {a b x n H i k : Nat}

theorem potencia (h : 0<n) : 3*4^n≤4*(3^n*(2^n-1)) := by
  cases n with
  | zero => omega
  | succ n =>
    clear h
    induction n with
    | zero => decide
    | succ n ih =>
      have v := Nat.mul_le_mul_left (3^(n+1))
        (show 2*(2^(n+1)-1)≤2^(n+1+1)-1 by rw [Nat.pow_succ 2 (n+1)]; omega)
      rw [Nat.mul_left_comm _ 2] at v
      rw [Nat.pow_succ 4 (n+1),Nat.pow_succ 3 (n+1),Nat.mul_comm (3^(n+1)) 3,Nat.mul_assoc 3]
      omega

theorem pasos (g : 0<a) : ∃ n, limite a≤2*n ∧ (n=0 ∨ 3*4^n≤4*(3^n*(a-1))) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    have baja : ∀ b, Baja a b → limite a≤limite b+2 →
        ∃ n, limite a≤2*n ∧ (n=0 ∨ 3*4^n≤4*(3^n*(a-1))) := by
      intro b r h
      obtain ⟨u,v,w⟩ := menor g r
      obtain ⟨n,t,y⟩ := ih _ v u
      refine ⟨n+1,by omega,.inr ?_⟩
      have e := Nat.mul_le_mul_left (3^n) w
      rw [Nat.mul_left_comm _ 4,Nat.mul_left_comm _ 3] at e
      rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc 3]
      rcases y with rfl|y <;> omega
    by_cases e : a=1
    · exact ⟨0,by rw [limite,if_pos (by omega)]; omega,.inl rfl⟩
    by_cases p : a%2=0
    · exact baja (T a) (.inl ⟨p,Salidas.paso _ (by omega)⟩) (by rw [par g p]; omega)
    by_cases d : a%4=1
    · exact baja ((3*a+1)/4) (.inr (.inl ⟨by omega,d,by omega⟩)) (by rw [doble (by omega) d]; omega)
    by_cases z : Vertical a
    · have w : a=2*(a/2)+1 := by omega
      apply baja (a/2) (.inr (.inr (.inr ⟨by omega,by omega,rfl,z⟩)))
      conv => lhs; rw [w]
      rw [w] at z
      rw [vertical (by omega) z]; omega
    obtain ⟨_,⟨n,u,b,o,_⟩,_⟩ := VecinasPrefijo.existe a
    rw [tres (by omega) z,valor b o]
    match n with
    | 0 | 1 => omega
    | k+2 =>
      have v : 2^(k+2)≤a+1 := by
        rw [b]
        exact Nat.le_mul_of_pos_right _ (by omega)
      rw [Nat.pow_succ 2 (k+1)] at v
      refine ⟨k+1,by omega,.inr ?_⟩
      exact Nat.le_trans (potencia (by omega)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))

theorem bloques (h : 5*k≤n) : 3^n*4^k≤4^n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  have u := Nat.pow_le_pow_left (by decide : 3^5*4≤4^5) k
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at u
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_right_comm]
  exact Nat.mul_le_mul u (Nat.pow_le_pow_left (by decide) j)

theorem bits (g : 0<a) (h : a≤4^k) : limite a≤10*k := by
  obtain ⟨n,r,h1|p⟩ := pasos g
  · omega
  by_cases l : n≤5*k
  · omega
  cases n with
  | zero => omega
  | succ n =>
    have u := bloques (n:=n) (k:=k) (by omega)
    have v := Nat.mul_lt_mul_of_pos_left (show a-1<4^k by omega)
      (show 0<3^n from Nat.pow_pos (by decide))
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc 3 (3^n)] at p
    omega

theorem techo (x i : Nat) : iterar i x≤2^i*x := by
  induction i with
  | zero => simp [iterar]
  | succ i ih =>
    rw [sumar i 1,Nat.pow_succ',Nat.mul_assoc]
    change T (iterar i x)≤2*(2^i*x)
    unfold T; split <;> omega

theorem longitud (g : 0<x) (h : x≤2^k) :
    fin H x+2≤H+10*((k+H+1)/2)+2 := by
  have l : iterar H x≤4^((k+H+1)/2) := by
    apply Nat.le_trans (techo x H)
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    rw [← Nat.pow_add,show (4:Nat)=2^2 by decide,← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := bits (positivo g H) l
  unfold fin
  omega

end PlazoHojas
#print axioms PlazoHojas.pasos
#print axioms PlazoHojas.longitud
