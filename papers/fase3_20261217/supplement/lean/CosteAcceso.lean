/- Primer contacto con una arista que emplea una hipótesis de inducción,
   con la base, o con el otro sitio. Cada arista ordinaria cuesta un paso. -/
import ReservaTernaria
import AltosTriangulo

namespace CosteAcceso
open Salidas

def Meta (k a : Nat) :=
  a=81*k+20 ∨ 12*(a+1)≤9*k+2 ∨ ∃ l, l<k ∧ (a=9*l+2 ∨ a=81*l+20)

inductive Camino (k : Nat) : Nat → Nat → Nat → Prop where
  | fin {a} : Meta k a → Camino k a 0 0
  | directo {a i j} : Camino k (T a) i j → Camino k a (i+1) j
  | inverso {b i j} : Camino k b i j → Camino k (T b) i (j+1)

theorem comprimir {k a i j : Nat} (c : Camino k a i j) :
    ∃ b, Meta k b ∧ iterar i a=iterar j b := by
  induction c with
  | fin h => exact ⟨_,h,rfl⟩
  | directo _ ih => exact ih
  | @inverso b i j _ ih =>
    obtain ⟨z,p,h⟩ := ih
    refine ⟨z,p,?_⟩
    rw [← abrir, sumar i 1, h, sumar j 1]

theorem precio {k s m n i j r : Nat} (e : 9*k+2+1=2^(s+3)*n)
    (d : 3^(r+1) ∣ k) (v : 2^m≤3^r) (c : Camino k (9*k+2) i j) :
    s<i ∨ i+m<j ∨ s<j := by
  by_cases u : s<i
  · exact Or.inl u
  have l : i≤s := by omega
  have a := AltosTriangulo.primero e l
  by_cases tardo : i+m<j
  · exact Or.inr (Or.inl tardo)
  obtain ⟨b,p,g⟩ := comprimir c
  have t : 2^i ∣ 9*k+2+1 := by
    rw [e]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : i≤s+3)) (Nat.dvd_mul_right _ _)
  obtain ⟨w,f⟩ := t
  have lmenor : 2^(j-i)≤3^r := Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j-i≤m)) v
  have y := ReservaTernaria.barrera f d lmenor g.symm
  rcases p with r | r | ⟨z,r,h⟩
  · by_cases q : j≤s
    · have b' := AltosTriangulo.segundo (x:=9*k+2) (y:=81*k+20) (a:=7) (m:=9*n)
        (by rw [Nat.mul_left_comm]; omega) (Or.inl ⟨rfl,by omega⟩) q
      subst b; omega
    · exact Or.inr (Or.inr (by omega))
  · have := y.1; omega
  · have := y.2 z r; omega

theorem coste {k m n i j r : Nat} (e : 9*k+2+1=2^(m+3)*n)
    (d : 3^(r+1) ∣ k) (v : 2^m≤3^r) (c : Camino k (9*k+2) i j) : m<i+j := by
  have := precio e d v c
  omega


theorem reserva (m : Nat) : ∃ r, 2^m≤3^r ∧ 3^r<3*2^m := by
  induction m with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨r,a,b⟩ := ih
    rw [Nat.pow_succ']
    by_cases e : 2*2^m≤3^r
    · exact ⟨r,e,by omega⟩
    · refine ⟨r+1,?_⟩
      rw [Nat.pow_succ' (m:=3)]
      omega

theorem levantar (l a b : Nat) (p : a%2=1) :
    ∃ v n, v<2^l ∧ a*v+b=2^l*n := by
  induction l with
  | zero => exact ⟨0,b,by decide,by simp⟩
  | succ l ih =>
    obtain ⟨v,n,h,e⟩ := ih
    by_cases z : n%2=0
    · refine ⟨v,n/2,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(n/2)=n by omega]
      omega
    · refine ⟨v+2^l,(n+a)/2,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*((n+a)/2)=n+a by omega,
          Nat.mul_add,Nat.mul_add,← e,Nat.mul_comm (2^l) a]
      omega

theorem intervalo {a q l : Nat} (p : q%2=1) (b : q*2^l<a) :
    ∃ k n, a≤k ∧ k<2*a ∧ q ∣ k ∧ 9*k+2+1=2^l*n := by
  let u := a/q+1
  have e : a<q*u ∧ q*u≤a+q := by
    have g := Nat.mod_add_div a q
    have z := Nat.mod_lt a (by omega : 0<q)
    unfold u
    rw [Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨v,n,t,s⟩ := levantar l (9*q) (9*(q*u)+3) (by omega)
  have r := Nat.mul_le_mul_left q (show v+1≤2^l by omega)
  rw [Nat.mul_add,Nat.mul_one] at r
  refine ⟨q*(v+u),n,?_,?_,⟨v+u,rfl⟩,?_⟩
  · rw [Nat.mul_add]; omega
  · rw [Nat.mul_add]; omega
  · rw [Nat.mul_add q v, Nat.mul_add 9]
    rw [Nat.mul_assoc 9 q v] at s
    omega

theorem franja {m h : Nat} (b : 2*m+7≤h) :
    ∃ k, 2^h≤k ∧ k<2^(h+1) ∧
      ∀ i j, Camino k (9*k+2) i j → m<i ∨ m<j := by
  obtain ⟨r,p,u⟩ := reserva m
  have impar : 3^(r+1)%2=1 := by
    rw [Nat.pow_mod]; simp
  have c : 3^(r+1)*2^(m+3)<2^h := by
    have g := Nat.pow_le_pow_right (by decide : 0<2) b
    rw [show 2*m+7=m+(m+3)+4 by omega,Nat.pow_add 2 _ 4,Nat.pow_add 2 m (m+3)] at g
    have t := Nat.mul_lt_mul_of_pos_right u (Nat.pow_pos (n:=m+3) (by decide : 0<2))
    rw [Nat.mul_assoc] at t
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega
  obtain ⟨k,n,a,d,l,e⟩ := intervalo impar c
  refine ⟨k,a,by rw [Nat.pow_succ']; exact d,?_⟩
  intro i j z
  have := precio e l p z
  omega

#print axioms franja
-- Constantes para m=⌊h/100⌋ y m=⌊h/61⌋.
theorem alturas : (2:Nat)^99000 < 3^(638*98) ∧ (2:Nat)^60000 < 3^(642*59) := by decide +kernel

theorem entropias : (2:Nat)^944*638^638*362^362 < 1000^1000 ∧
    (2:Nat)^941*642^642*358^358 < 1000^1000 ∧
    944*98*10 > 9251*100 ∧ 941*59*10 > 9101*61 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem ejemplo :
    9*1156437+2=10407935 ∧ 760581<1156437 ∧ 81*760581+20=61607081 ∧
    iterar 20 61607081=10407935 ∧ iterar 120 10407935=1 := by decide +kernel

#print axioms ejemplo
#print axioms comprimir
#print axioms precio
#print axioms coste
#print axioms alturas
#print axioms entropias
end CosteAcceso
