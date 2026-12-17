/- Vecinos de la fila 19. El menor visitante distinto de la racha de 9t+7
   con presupuesto de impares está en 12t+9. -/
import EntradaDirecta
import EntradaMenor

namespace VisitaSiete
open Salidas TresUnos EntradaMenor

theorem formaPeso {i a v : Nat} (h : iterar i a+1=3^i*v) :
    ∃ e m, peso i a+e=i ∧ Forma (3^e) m ∧ a+m=3^e*(2^i*v) := by
  induction i generalizing a v with
  | zero =>
    simp only [iterar, Nat.pow_zero, Nat.one_mul] at h
    exact ⟨0,1,rfl,Or.inl ⟨rfl,rfl⟩,by simp [h]⟩
  | succ i ih =>
    rw [abrir,Nat.pow_succ,Nat.mul_assoc] at h
    obtain ⟨w,m,c,f,e⟩ := ih h
    rw [Nat.mul_left_comm (2^i),Nat.mul_left_comm (3^w)] at e
    rw [Nat.pow_succ' (m:=2),Nat.mul_assoc,peso]
    unfold Forma at f
    unfold T at e
    split at e
    · refine ⟨w+1,2*m,by omega,?_,?_⟩
      · unfold Forma; rw [Nat.pow_succ']; omega
      · rw [Nat.pow_succ',Nat.mul_assoc, Nat.mul_left_comm (3^w)]; omega
    · refine ⟨w,(2*m+1)/3,by omega,?_,?_⟩
      · unfold Forma; omega
      · rw [Nat.mul_left_comm (3^w)]; omega

theorem sombra {j A n c : Nat} (hc : 0<c) (e : iterar j A=c+3^(peso j A)*n) :
    ∃ b, 0<b ∧ A=b+2^j*n ∧ iterar j b=c ∧ peso j b=peso j A := by
  induction j generalizing A n with
  | zero =>
    simp only [iterar,peso,Nat.pow_zero,Nat.one_mul] at e
    exact ⟨c,hc,by simpa using e,rfl,rfl⟩
  | succ j ih =>
    rw [abrir,peso,Nat.pow_add,Nat.mul_assoc] at e
    obtain ⟨b,p,g,a,w⟩ := ih e
    rw [Nat.pow_succ',Nat.mul_assoc]
    by_cases h : A%2=0
    · rw [h,Nat.pow_zero,Nat.one_mul] at g
      have := (show A=2*T A by unfold T; split <;> omega)
      refine ⟨2*b,by omega,by omega,?_⟩
      rw [abrir,peso,peso,paso (x:=2*b) b (by omega),a,w]
      omega
    · rw [show A%2=1 by omega,Nat.pow_one,Nat.mul_left_comm (2^j)] at g
      have := (show 3*A+1=2*T A by unfold T; split <;> omega)
      refine ⟨(2*b-1)/3,by omega,by omega,?_⟩
      rw [abrir,peso,peso,paso (x:=(2*b-1)/3) b (by omega),a,w]
      omega

def Bajo (b : Nat) : Prop :=
  b ≤ 6 ∨ b=8 ∨ b=10 ∨ b=11 ∨ b=13 ∨ b=17 ∨ b=20 ∨ b=26

theorem bajo {b : Nat} (h : Bajo b) (d : Nat) : Bajo (iterar d b) := by
  induction d generalizing b with
  | zero => exact h
  | succ d ih =>
    apply ih
    unfold Bajo at *
    unfold T
    split <;> omega

theorem chico {d b q m : Nat} (f : Forma q m) (g : iterar d b+m=8*q) :
    (b=7 ∧ d=0 ∧ q=1) ∨ (b=9 ∧ d=2 ∧ q=1) ∨ 10≤b := by
  have fuera : ¬ Bajo (iterar d b) := by unfold Bajo; unfold Forma at f; omega
  by_cases hb : Bajo b
  · exact False.elim (fuera (bajo hb d))
  unfold Bajo at hb
  rcases (show b=7 ∨ b=9 ∨ 10≤b by omega) with rfl | rfl | h
  · cases d with
    | zero => simp only [iterar] at g; unfold Forma at f; omega
    | succ d => exact False.elim (fuera (bajo (b:=11) (by unfold Bajo; omega) d))
  · match d with
    | 0 => change 9+m=8*q at g; unfold Forma at f; omega
    | 1 => change 14+m=8*q at g; unfold Forma at f; omega
    | 2 => change 7+m=8*q at g; unfold Forma at f; omega
    | d+3 => exact False.elim (fuera (bajo (b:=11) (by unfold Bajo; omega) d))
  · exact Or.inr (Or.inr h)

theorem antes {t j d a v : Nat} (e : 9*t+7+1=2^(j+(d+1))*v)
    (h : iterar j a=iterar (j+(d+1)) (9*t+7)) : 12*t+9≤a := by
  have z : iterar j a+1=3^j*(3^(d+1)*v) := by
    rw [h,Triangulo.racha _ _ _ e,Nat.pow_add,Nat.mul_assoc]
  obtain ⟨q,m,f,r⟩ := forma z
  let b := 2^j*(3^(d+1)*v)
  change a+m=q*b at r
  have p : 3*(9*t+8)≤2*b := by
    rw [Nat.pow_add,Nat.pow_succ' (n:=d),Nat.mul_assoc,Nat.mul_assoc 2,
        Nat.mul_left_comm (2^j)] at e
    have l := Nat.mul_le_mul_left (2^j) (Nat.mul_le_mul_right v
      (Nat.pow_le_pow_left (by decide : 2≤3) d))
    unfold b
    rw [Nat.pow_succ',Nat.mul_assoc 3,Nat.mul_left_comm (2^j)]
    omega
  have w := Nat.mul_le_mul_left q (show 2≤b by omega)
  have x := Nat.mul_le_mul_right b (show 1≤q by unfold Forma at f; omega)
  by_cases u : q=1
  · rw [u,Nat.one_mul] at r; unfold Forma at f; omega
  · have := Nat.mul_le_mul_right (b-1) (show 2≤q by unfold Forma at f; omega)
    rw [Nat.mul_sub q,Nat.mul_one] at this
    unfold Forma at f
    omega

theorem despues {t i d a v r : Nat} (ht : 3^r ∣ t) (e : 9*t+7+1=2^i*v)
    (h : iterar (d+i) a=iterar i (9*t+7)) (p : peso (d+i) a≤i+r+2) :
    (a=9*t+7 ∧ d=0) ∨ 12*t+9≤a := by
  rw [sumar] at h
  rw [EntradaDirecta.sumarPeso] at p
  have z : iterar i (iterar d a)+1=3^i*v := by rw [h,Triangulo.racha _ _ _ e]
  obtain ⟨l,m,c,f,g⟩ := formaPeso z
  rw [← e] at g
  let q := 3^l
  change Forma q m at f
  have dv : 3^(peso d a) ∣ q*(9*t) := by
    apply Nat.dvd_trans (Nat.pow_dvd_pow 3 (show peso d a≤l+(2+r) by omega))
    rw [Nat.pow_add, Nat.pow_add 3 2]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ ht)
  obtain ⟨n,dn⟩ := dv
  change iterar d a+m=q*(9*t+7+1) at g
  rw [show 9*t+7+1=8+9*t by omega,Nat.mul_add,dn, Nat.mul_comm q 8] at g
  have hc : 0<8*q-m := by unfold Forma at f; omega
  obtain ⟨b,_,ha,hb,hw⟩ := sombra hc (j:=d) (A:=a) (n:=n) (by omega)
  rcases chico f (show iterar d b+m=8*q by omega) with ⟨rfl,rfl,hq⟩ | ⟨rfl,rfl,hq⟩ | big
  · rw [hq,Nat.one_mul] at dn
    simp only [peso,Nat.pow_zero,Nat.one_mul] at dn ha
    omega
  · rw [hq,Nat.one_mul,← hw] at dn
    change 9*t=3*n at dn
    change a=9+4*n at ha
    omega
  · have bound := EntradaDirecta.techo d b
    rw [hw,hb] at bound
    have k := Nat.mul_le_mul_right n (Nat.le_trans
      (Nat.mul_le_mul_left (3^(peso d a)) (show 11≤b+1 by omega))
      (Nat.le_trans bound (Nat.mul_le_mul_left (2^d)
        (show 8*q-m+1≤8*q by unfold Forma at f; omega))))
    rw [Nat.mul_comm _ 11,Nat.mul_assoc 11,← dn] at k
    have key : q*(11*(9*t))≤q*(8*(2^d*n)) := by
      rw [Nat.mul_left_comm q 11]
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using k
    have := Nat.le_of_mul_le_mul_left key (show 0<q by omega)
    omega

theorem minimo {t i j a r : Nat} (ht : 3^r ∣ t) (e : 2^i ∣ 9*t+7+1)
    (h : iterar j a=iterar i (9*t+7)) (p : peso j a≤i+r+2) :
    (a=9*t+7 ∧ j=i) ∨ 12*t+9≤a := by
  obtain ⟨v,hv⟩ := e
  by_cases hj : j<i
  · rw [show i=j+(i-j-1+1) by omega] at hv h
    exact Or.inr (antes hv h)
  · rw [show j=j-i+i by omega] at h p
    have := despues ht hv h p
    omega

theorem alcanza (t i : Nat) : iterar (2+i) (12*t+9)=iterar i (9*t+7) ∧
    peso (2+i) (12*t+9)≤i+1 := by
  have c : ∀ d b, peso d b≤d := by
    intro d
    induction d with
    | zero => intro b; simp [peso]
    | succ d ih => intro b; have := ih (T b); rw [peso]; omega
  rw [sumar,EntradaDirecta.sumarPeso]
  have u : T (12*t+9)=2*(9*t+7) := paso _ (by omega)
  have v : T (2*(9*t+7))=9*t+7 := paso _ (by omega)
  simp only [iterar,peso,u,v, Nat.zero_add]
  refine ⟨trivial,?_⟩
  have := c i (9*t+7)
  omega

#print axioms minimo
#print axioms alcanza
end VisitaSiete
