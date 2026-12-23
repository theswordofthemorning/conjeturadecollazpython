import CodexBDosEntradas

/- Codex B · Muchas cimas pares alcanzarán el mismo sitio al mismo
   reloj y con el mismo peso. El control de altura se transmite
   hacia atrás en cada extensión. -/
namespace CodexBTroncoPar
open Salidas Reinicios CodexBDosEntradas
variable {x y z k a b d t i j : ℕ}

def Entra (x k d z : ℕ) := z%6=2 ∧ iterar d z=x ∧ peso d z=k ∧
  (∀ i≤d, 3^k*iterar i z≤2^d*x) ∧ (∀ i≤d, 3^peso i z≤2^i)

theorem peso_le (z : ℕ) (h : i≤j) : peso i z≤peso j z := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Cota.sumaPeso]
  omega

theorem prolonga (f : ∀ i≤d, 3^peso i z≤2^i) (l : 3^peso (d+a) z≤2^d) :
    ∀ i≤d+a, 3^peso i z≤2^i := by
  intro i p
  rcases le_total i d with h|h
  · exact f i h
  exact le_trans (Nat.pow_le_pow_right (by decide) (peso_le z p))
    (l.trans (Nat.pow_le_pow_right (by decide) h))

theorem extiende (p : Paso x a y) (u : Entra y k d z)
    (l : 3^(k+1)≤2^d) : Entra x (k+1) (d+a) z := by
  obtain ⟨e,w,g⟩ := p.ruta
  obtain ⟨r,s,h,f,v⟩ := u
  have m : peso (d+a) z=k+1 := by rw [Cota.sumaPeso,s,w,h]
  refine ⟨r,by rw [sumar,s,e],m,?_,prolonga v (by rwa [m])⟩
  intro i v
  rcases le_or_gt i d with q|q
  · have b := Nat.mul_le_mul_left 3 (f i q)
    have t := Nat.mul_le_mul_left (2^d) (show 3*y≤2^a*x by have := p.antes;omega)
    rw [pow_add 2,pow_succ 3 k]
    linarith only [b,t]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le q.le
  rw [sumar,s,pow_add 2,mul_assoc]
  exact Nat.mul_le_mul l (g _ (by omega))

theorem primera (p : Paso x a y) (l : 3≤2^d) (e : (2^d*y)%6=2) :
    Entra x 1 (d+a) (2^d*y) := by
  obtain ⟨r,w,g⟩ := p.ruta
  obtain ⟨u,f⟩ := CodexBPaso.quitar_pares d y
  have m : peso (d+a) (2^d*y)=1 := by rw [Cota.sumaPeso,u,f,w]
  have t (i : ℕ) (h : i≤d) : 3^peso i (2^d*y)≤2^i := by
    have b := peso_le (2^d*y) h
    rw [f] at b
    rw [Nat.eq_zero_of_le_zero b,pow_zero]
    exact Nat.one_le_pow i 2 (by decide)
  refine ⟨e,by rw [sumar,u,r],m,?_,prolonga t (by rwa [m,pow_one])⟩
  intro i h
  rw [pow_one,pow_add]
  rcases le_or_gt i d with q|q
  · have b := Nat.mul_le_mul_left 3 (pares (x:=y) q)
    have t := Nat.mul_le_mul_left (2^d) (show 3*y≤2^a*x by have := p.antes;omega)
    linarith only [b,t]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le q.le
  rw [sumar,u,mul_assoc]
  exact Nat.mul_le_mul l (g _ (by omega))

theorem arranque (h : x%3≠0) (l : 8≤d) : ∃ z, Entra x 1 d z := by
  obtain ⟨a,b,y,z,p,q,_,t,v,w,m⟩ := dos h
  have f {i y : ℕ} (e : Paso x i y) (s : i≤6)
      (r : 2^(d-i)*y%3=2) : Entra x 1 d (2^(d-i)*y) := by
    have g : 3≤2^(d-i) :=
      le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_right (by decide) (by omega))
    have u : 2∣2^(d-i)*y := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have c := primera e g (show 2^(d-i)*y%6=2 by omega)
    rwa [Nat.sub_add_cancel (by omega : i≤d)] at c
  rcases modulo (show (d-a)%2=(d-b)%2 by omega) p.sigue q.sigue m with u|u
  · exact ⟨_,f p (by omega) u⟩
  exact ⟨_,f q v u⟩

theorem separa (e : iterar i z=y) (s : peso i z=k)
    (p : y%2=1) (u : i<j) : peso j z≠k := by
  obtain ⟨r,t⟩ := Nat.exists_eq_add_of_le u
  rw [t,Cota.sumaPeso,CodexBImparesDistintos.peso_uno,e,p,s]
  omega

end CodexBTroncoPar

#print axioms CodexBTroncoPar.extiende
#print axioms CodexBTroncoPar.arranque
#print axioms CodexBTroncoPar.separa
