import FechaSocio
import BandaPar

/- Una reunión después de s impares equivale a una llegada a la
   altura 2^e*(X+1)-m. F consume e pares y s impares desde m. -/
namespace HuellaPar
open Salidas Reinicios ImparesSocio
variable {s e t D X y z m v : ℕ}

def marca (s e m : ℕ) : Prop := 0<m ∧ m≤2^e ∧ Termina (s+e) m e

theorem retira (p : X+1=2^s*v) (w : peso (s+e) z=s)
    (q : iterar (s+e) z=iterar s X) :
    ∃ m, marca s e m ∧ z+m=2^e*(X+1) := by
  have u : 2^(s+e)*(iterar s X+1) = 3^s*(2^e*(X+1)) := by
    rw [racha p,p,pow_add]
    ring
  have a : z<2^e*(X+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^s)
    have f := BasesPadres.cota (s+e) z
    rw [q,w] at f
    rw [←u]
    exact lt_of_le_of_lt f (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity))
  have b : 2^e*(X+1) ≤ z+2^e := by
    have h := RelojPar.altos (s+e) z
    rw [q,w,show s+e-s=e by omega,u] at h
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le a.le
  have r : z+m=2^(s+e)*v := by rw [←hm,p,pow_add,mul_left_comm,mul_assoc]
  have k := misma_paridad r
  have j := PuenteFases.traslado _ _ _ _ (by omega : 0<m) r
  rw [←k,w,q,←racha p] at j
  exact ⟨m,⟨by omega,by omega,Nat.add_left_cancel j,by rw [←k,w]⟩,hm.symm⟩

theorem necesita (l : 2^s ∣ X+1) (m' : y<X) (q : iterar D y=iterar s X) :
    ∃ t e m, D=t+(s+e) ∧ marca s e m ∧ iterar t y+m=2^e*(X+1) := by
  have b := barrera l (show 3^0 ∣ X by simp) m' q
  obtain ⟨t,k,d,g⟩ := tramo (show s≤peso D y by omega)
  have h := Cota.tope k (iterar t y)
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show s≤k by omega)
  rw [d,sumar] at q
  obtain ⟨m,z,w⟩ := retira (Classical.choose_spec l) g q
  exact ⟨t,e,m,d,z,w⟩

theorem devuelve (l : 2^s ∣ X+1) (p : marca s e m)
    (q : iterar t y+m=2^e*(X+1)) : iterar (t+(s+e)) y=iterar s X := by
  obtain ⟨v,b⟩ := l
  have r : iterar t y+m=2^(s+e)*v := by rw [q,b,pow_add,mul_left_comm,mul_assoc]
  have k := PuenteFases.traslado _ _ _ _ p.1 r
  have w : PuenteFases.peso (s+e) m=s := Nat.add_right_cancel p.2.2.2
  rw [w,p.2.2.1,←racha b] at k
  rw [sumar]
  exact Nat.add_right_cancel k

#print axioms retira
#print axioms necesita
#print axioms devuelve
end HuellaPar
