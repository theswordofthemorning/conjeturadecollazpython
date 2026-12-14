/- Parametrización del índice manteniendo fijo el multiplicador t. -/
import MargenY
namespace FijoP
open SeparacionP PruebaM Salidas TresUnos SieteRelojes

def Q (s t : Nat) := (9^(2^s*t)-1)/2^(s+3)
def z (r t : Nat) := 3^(453+r)*Q (815+2*r) t

theorem expansion (s t : Nat) : 9^(2^s*t)=1+2^(s+3)*Q s t := by
  obtain ⟨q,hq⟩ := PruebaM.factor s t
  unfold Q
  rw [hq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem subir (s t : Nat) :
    Q (s+1) t=Q s t+2^(s+2)*(Q s t*Q s t) := by
  have h := expansion (s+1) t
  rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_comm 2 (2^s*t),Nat.pow_mul,expansion s t,Nat.pow_two,
    Nat.add_mul,Nat.one_mul,Nat.mul_add (2^_ * _),Nat.mul_one,Nat.add_assoc] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (s+1+3))
  apply Nat.add_left_cancel (n:=1)
  rw [←h,Nat.mul_add (2^(s+1+3)),show s+1+3=s+3+1 by omega,
    Nat.pow_succ 2 (s+3),Nat.mul_assoc (2^(s+3)) 2,Nat.two_mul,
    Nat.mul_add (2^(s+3)),Nat.add_assoc (2^(s+3)*Q s t)]
  congr 3
  rw [show 2^(s+3)*2*(2^(s+2)*(Q s t*Q s t))=
    2^(s+3)*(2*2^(s+2))*(Q s t*Q s t) by ac_rfl,
    ←Nat.pow_succ']
  ac_rfl

theorem fijo {s k : Nat} (hs : k≤s+2) (t l : Nat) :
    Q (s+l) t%2^k=Q s t%2^k := by
  induction l with
  | zero => rfl
  | succ l ih =>
    obtain ⟨b,hb⟩ := Nat.pow_dvd_pow 2 (show k≤s+l+2 by omega)
    rw [←Nat.add_assoc,subir,hb,Nat.mul_assoc (2^k),Nat.add_mul_mod_self_left,ih]

theorem residuo (t : Nat) : Q 1 t%8=5*t%8 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h := expansion 1 (t+1)
    rw [Nat.mul_succ,Nat.pow_add,expansion 1 t] at h
    change (1+16*Q 1 t)*81=1+16*Q 1 (t+1) at h
    omega

#print axioms subir
#print axioms residuo


theorem ocho (r t : Nat) : z r t%8=(3^(453+r)*(5*t))%8 := by
  have hc := fijo (s:=1) (k:=3) (by decide) t (814+2*r)
  rw [show 1+(814+2*r)=815+2*r by omega,residuo] at hc
  unfold z
  rw [←Nat.mul_mod_mod,show 8=2^3 by decide,hc,Nat.mul_mod_mod]

theorem impar (r : Nat) {t : Nat} (ht : t%2=1) : z r t%2=1 := by
  have h := congrArg (·%2) (ocho r t)
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] at h
  rw [h,Nat.mul_mod,Nat.pow_mod,Nat.mul_mod 5,ht]
  simp

theorem siguiente (r t : Nat) : z (r+1) t%8=3*(z r t%8)%8 := by
  rw [ocho,ocho,Nat.mul_mod_mod,←Nat.add_assoc,Nat.pow_succ',Nat.mul_assoc]

theorem trasladar_z {k r : Nat} (hr : k≤815+2*r+2) (t i : Nat) :
    z (r+2*i) t%2^k=9^i*z r t%2^k := by
  have h := fijo hr t (4*i)
  unfold z
  rw [show 815+2*(r+2*i)=815+2*r+4*i by omega,←Nat.add_assoc,Nat.pow_add,
    Nat.pow_mul,show 3^2=9 by decide,Nat.mul_comm (3^(453+r)),Nat.mul_assoc]
  rw [←Nat.mul_mod_mod (9^i),←Nat.mul_mod_mod (3^(453+r)),h,Nat.mul_mod_mod (3^(453+r)),Nat.mul_mod_mod]

theorem clase {k r t w : Nat} (hr : k+3≤815+2*r+2) (ht : t%2=1) (hw : w<2^(k+3))
    (he : z r t%8=w%8) :
    ∃ i, i<2^k ∧ ∀ j, z (r+2*(i+2^k*j)) t%2^(k+3)=w := by
  obtain ⟨i,u,hi,hu⟩ := Banda.acotado (impar r ht) he hw
  refine ⟨i,hi,fun j => ?_⟩
  rw [trasladar_z hr,Banda.periodo,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    hu,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hw]

#print axioms clase


theorem alternativa {t : Nat} (ht : t%2=1) (r : Nat) :
    (z r t%8=1 ∨ z r t%8=7) ∨ (z (r+1) t%8=1 ∨ z (r+1) t%8=7) := by
  rw [siguiente]
  have := impar r ht
  rcases (show z r t%8=1 ∨ z r t%8=3 ∨ z r t%8=5 ∨ z r t%8=7 by omega) with h|h|h|h <;> rw [h] <;> decide

theorem opuesta {t : Nat} (ht : t%2=1) (r : Nat) :
    (z r t%8=3 ∨ z r t%8=5) ∨ (z (r+1) t%8=3 ∨ z (r+1) t%8=5) := by
  rw [siguiente]
  have := impar r ht
  omega

def grupo (d : Nat) := if d≤2 then 20 else if d≤4 then 9 else
  if d=5 then 63 else if d=6 then 25 else 36

def Datos (m r : Nat) :=
    iterar m (Y 12)=2 ∧ peso m (Y 12)=426+r ∧
    ∀ j : Fin 7, let d := j.val+1
      iterar m (destino (Y 12) d)=1 ∧ peso m (destino (Y 12) d)+2*d=426+r+grupo d

instance (m r : Nat) : Decidable (Datos m r) := by unfold Datos; infer_instance

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem base : Datos 872 0 := by decide +kernel

theorem vuelta (r : Nat) : Datos (872+2*r) r := by
  induction r with
  | zero => exact base
  | succ r ih =>
    obtain ⟨ha,hp,h⟩ := ih
    rw [Nat.mul_succ,←Nat.add_assoc]
    obtain ⟨ha',hp'⟩ := dos (Or.inr ha)
    refine ⟨ha'.trans ha,by omega,?_⟩
    intro j
    obtain ⟨hb,hq⟩ := h j
    obtain ⟨hb',hq'⟩ := dos (Or.inl hb)
    exact ⟨hb'.trans hb,by omega⟩

#print axioms vuelta
end FijoP
