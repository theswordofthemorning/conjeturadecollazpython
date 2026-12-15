/- En la zona rígida, ambos derechos son inaccesibles y cualquier
   visitante al centro llega por el mismo último paso que el origen. -/
import CosteBloque
import PrefijosSalida
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

def FaseBloque (d : Nat) := d=8 ∨ d=12 ∨ d=18 ∨ d=27

def Rigido (w B y c d : Nat) : Prop :=
  c≤w ∧ FaseBloque d ∧ 3^c ∣ 11*(y+1)+d ∧ 2^c*3^(B+1)*92<11*3^c

theorem impideFuera {w B y c d z t P : Nat} (r : Rigido w B y c d)
    (q : FueraBloque t) (l : t≤92) (f : 3^c ∣ 11*(z+1)+t)
    (p : w+2≤P) {m j : Nat} (u : 2^j*3^(P-peso j m)≤9*2^(w+B))
    (v : iterar j m=z) : False := by
  rw [←v] at f
  have h := frenaBloque r.1 p u q f
  exact Nat.not_le_of_lt r.2.2.2 (Nat.le_trans h (Nat.mul_le_mul_left _ l))

theorem fueraDerecho {w B y c d n a : Nat} (r : Rigido w B y c d) (l : a=1 ∨ a=2) :
    ¬Listo n (w+B) (w+2+1) (3*y+a) := by
  rintro ⟨m,j,_,_,v,_,u⟩
  have f := r.2.1
  unfold FaseBloque at f
  apply impideFuera (t:=3*d+11*(2-a)) r _ _ _ (by omega) u v
  · unfold FueraBloque; omega
  · omega
  · rw [show 11*(3*y+a+1)+(3*d+11*(2-a))=3*(11*(y+1)+d) by omega]
    exact Nat.dvd_mul_left_of_dvd r.2.2.1 _

theorem ultimoBloque {w B y c d m j : Nat} (r : Rigido w B y c d)
    (a : Alcanza (w+B) (w+2) y m j) :
    ∃ i, j=i+1 ∧ ((d=8 ∧ iterar i m%2=0) ∨ (d≠8 ∧ iterar i m%2=1)) := by
  obtain ⟨v,_,u⟩ := a
  obtain ⟨l,f,q,b⟩ := r
  have h : 0<c := by
    by_cases t : c=0
    · rw [t] at b
      have := Nat.pow_pos (n:=B+1) (by decide : 0<3)
      omega
    · omega
  cases j with
  | zero =>
    rw [show peso 0 m=0 by simp [peso]] at u
    have g := margenBloque (Nat.le_refl _) (Nat.zero_le _) l (Nat.le_refl _) u
    simp only [Nat.sub_zero,Nat.pow_zero,Nat.mul_one] at g
    rw [Nat.pow_succ 3,←Nat.mul_assoc] at b
    omega
  | succ j =>
    refine ⟨j,rfl,?_⟩
    rw [(ultimo j m).1] at v
    rw [(ultimo j m).2] at u
    rcases marcha (iterar j m) with ⟨a,e⟩|⟨a,e⟩
    · by_cases t : d=8
      · exact Or.inl ⟨t,a⟩
      rw [a,Nat.add_zero (peso j m),Nat.pow_succ',Nat.mul_assoc] at u
      have g : 2^j*3^(w+2-peso j m)≤9*2^(w+B) := by omega
      have z := Nat.dvd_mul_left_of_dvd q 2
      rw [show 2*(11*(y+1)+d)=11*(iterar j m+1)+(2*d+11) by omega] at z
      unfold FaseBloque at f
      have k := frenaBloque l (Nat.le_refl _) g
        (show FueraBloque (2*d+11) by unfold FueraBloque; omega) z
      exact False.elim (Nat.not_le_of_lt b (Nat.le_trans k (Nat.mul_le_mul_left _ (by omega))))
    · obtain ⟨x,h3⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 1≤c from h)) q
      rw [Nat.pow_one] at h3
      exact Or.inr ⟨by omega,a⟩

theorem regresaBloque {n h c d : Nat}
    (r : Rigido (peso (h+1) n) (h+1-peso (h+1) n) (iterar (h+1) n) c d)
    (g : Falla n h) : Falla n (h+1) := by
  have e := Nat.add_sub_of_le (cantidad (h+1) n)
  have a : Alcanza (h+1) (peso (h+1) n+2) (iterar (h+1) n) n (h+1) :=
    ⟨rfl,by omega,by rw [Nat.add_sub_cancel_left,Nat.mul_comm]; exact Nat.le_refl _⟩
  have z := ultimoBloque r (by rw [e]; exact a : Alcanza _ _ _ n (h+1))
  obtain ⟨i,eq,t⟩ := z
  have ih : i=h := by omega
  subst i
  unfold Falla
  refine ⟨?_,by have := fueraDerecho (n:=n) r (Or.inl rfl); rwa [e] at this,
             by have := fueraDerecho (n:=n) r (Or.inr rfl); rwa [e] at this⟩
  rintro ⟨m,j,l,b,v⟩
  obtain ⟨j,rfl,u⟩ := ultimoBloque r (by rw [e]; exact v : Alcanza _ _ _ m j)
  have k : iterar j m%2=iterar h n%2 := by omega
  obtain ⟨v,q,s⟩ := v
  rw [(ultimo j m).1,(ultimo h n).1] at v
  rw [(ultimo j m).2,(ultimo h n).2,k] at q s
  rw [show peso h n+iterar h n%2+2=peso h n+2+iterar h n%2 by omega,Nat.add_sub_add_right,
      Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ 2 h] at s
  apply g.1
  refine ⟨m,j,l,b,?_,by omega,by omega⟩
  unfold T at v; split at v <;> split at v <;> omega

#print axioms fueraDerecho
#print axioms ultimoBloque
#print axioms regresaBloque
end RamaImpar
