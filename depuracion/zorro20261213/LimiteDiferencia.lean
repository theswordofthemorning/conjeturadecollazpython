/- Para que la diferencia llegue a cero con e pasos pares del
   visitante basta comprobar los primeros 4e pasos. -/
import DiferenciaSalida
namespace RamaImpar
set_option maxHeartbeats 2700000

theorem tiempoD {d l : Nat} (q : queda l d=0) :
    d+1≤2^(gastados l d) ∧
    ∃ j, j≤l ∧ queda j d=0 ∧ gastados j d=gastados l d ∧
      3^j*d≤2^j*5^(gastados l d) := by
  induction l generalizing d with
  | zero =>
    rw [queda] at q
    subst d
    exact ⟨by decide,0,by decide,by decide,by decide,by decide⟩
  | succ l ih =>
    by_cases a : d=0
    · subst d
      have z := recortaD (l:=0) (d:=0) (k:=l+1) rfl (by omega)
      rw [z.2]
      exact ⟨by decide,0,by omega,by decide,by decide,by decide⟩
    by_cases g : d=1
    · subst d
      have z := recortaD (l:=0) (d:=0) (k:=l) rfl (by omega)
      rw [gastados,show pasoD 1=0 by decide,z.2]
      exact ⟨by decide,1,by omega,by decide,by decide,by decide⟩
    rw [queda] at q
    obtain ⟨c,j,t,b,e,m⟩ := ih q
    rw [gastados]
    rcases Nat.mod_two_eq_zero_or_one d with u|u
    · have f : 2*pasoD d=3*d := by unfold pasoD; rw [if_pos u]; omega
      rw [u,Nat.zero_add]
      refine ⟨by omega,j+1,by omega,b,by rw [gastados,u,Nat.zero_add,e],?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,f.symm,Nat.pow_succ 2 j]
      rw [Nat.mul_left_comm, Nat.mul_comm (2^j) 2,Nat.mul_assoc 2]
      exact Nat.mul_le_mul_left 2 m
    · have f : 2*pasoD d+1=d := by unfold pasoD; split <;> omega
      rw [u,Nat.add_comm 1,Nat.pow_succ]
      refine ⟨by omega,j+1,by omega,b,by rw [gastados,e,u,Nat.add_comm],?_⟩
      rw [Nat.pow_succ 3 j,Nat.pow_succ 2 j,Nat.pow_succ 5]
      have r := Nat.mul_le_mul_left (3^j) (show 3*d≤10*pasoD d by omega)
      rw [←Nat.mul_assoc (3^j) 3,Nat.mul_left_comm (3^j) 10] at r
      rw [show 2^j*2*(5^(gastados l (pasoD d))*5)=10*(2^j*5^(gastados l (pasoD d))) by
        rw [show 10=2*5 by decide]; ac_rfl]
      omega

theorem cuatroGasto {j d e : Nat} (hd : 0<d) (b : 3^j*d≤2^j*5^e) :
    j≤4*e := by
  have u := Nat.le_trans (Nat.le_mul_of_pos_right _ hd) b
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le (show 4*e+1≤j by omega)
  rw [r,Nat.pow_add 3 _ k,Nat.pow_add 2 _ k,Nat.pow_succ 3,Nat.pow_succ 2] at u
  have f : 2^(4*e)*5^e≤3^(4*e) := by
    rw [Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) e
  have g := Nat.mul_le_mul f (Nat.pow_le_pow_left (by decide : 2≤3) k)
  have p := Nat.mul_pos (Nat.pow_pos (n:=4*e) (by decide : 0<3))
    (Nat.pow_pos (n:=k) (by decide : 0<3))
  rw [show 3^(4*e)*3*3^k=3*(3^(4*e)*3^k) by ac_rfl,
      show 2^(4*e)*2*2^k*5^e=2*(2^(4*e)*5^e*2^k) by ac_rfl] at u
  omega

theorem acotaD (d e l : Nat) :
    (queda l d=0 ∧ gastados l d=e) ↔
    d<2^e ∧ queda (min l (4*e)) d=0 ∧ gastados (min l (4*e)) d=e := by
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨m,j,v,q,b,f⟩ := tiempoD a
    have g : ∃ i, i≤l ∧ i≤4*gastados l d ∧ queda i d=0 := by
      by_cases z : d=0
      · exact ⟨0,by omega,by omega,z⟩
      exact ⟨j,v,cuatroGasto (by omega) f,q⟩
    obtain ⟨i,w,h,t⟩ := g
    have r := recortaD t (show i≤min l (4*gastados l d) by omega)
    exact ⟨m,r.1,r.2.trans (recortaD t w).2.symm⟩
  · rintro ⟨_,a,b⟩
    have g := recortaD a (Nat.min_le_left _ _)
    exact ⟨g.1,g.2.trans b⟩

#print axioms tiempoD
#print axioms cuatroGasto
#print axioms acotaD
end RamaImpar
