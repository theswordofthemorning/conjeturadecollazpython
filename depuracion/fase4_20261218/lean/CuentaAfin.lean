import LeyMayoritaria

/- La palabra de x, aplicada como transformación afín al real m,
   supera p/q. Se escribe sin división y se cuentan sus clases
   de llegada. La recurrencia conserva el sumando del paso impar. -/
namespace CuentaAfin
open Finset Salidas Reinicios Cota CuentaRamas
open scoped Classical
variable {x m p q a s J N d y : ℕ}

def Gana (d x m p q : ℕ) : Prop :=
  3^peso d x * (q*x) + 2^d*p < 3^peso d x*(q*m) + 2^d*(q*iterar d x)

def Pasa (m J p q y : ℕ) : Prop :=
  ∃ d≤J, ∃ x, iterar d x=y ∧ Gana d x m p q

theorem sin_pasos (g : Gana 0 x m p q) : p<q*m := by
  simp only [Gana,peso,iterar,pow_zero,one_mul] at g
  omega

theorem rama_par (g : Gana (d+1) x m p q) (e : iterar d x%2=0) :
    Gana d x m (2*p) q := by
  have z : 2*T (iterar d x)=iterar d x := by rw [T,ite_eq_left e];omega
  rw [Gana,sumaPeso,peso,peso,add_zero,e,add_zero,
    Salidas.sumar,iterar,iterar,pow_succ] at g
  unfold Gana
  have r := congrArg (fun k => 2^d*(q*k)) z
  linarith only [r,g]

theorem rama_impar (g : Gana (d+1) x m p q) (e : iterar d x%2=1)
    (h : q≤2*p) : Gana d x m (2*p-q) (3*q) := by
  have z : 2*T (iterar d x)=3*iterar d x+1 := by rw [T,ite_eq_right (by omega)];omega
  rw [Gana,sumaPeso,peso,peso,add_zero,e,pow_succ,
    Salidas.sumar,iterar,iterar,pow_succ 2] at g
  unfold Gana
  have r := congrArg (fun k => 2^d*(q*k)) z
  have t := congrArg (fun k => 2^d*k) (Nat.sub_add_cancel h)
  linarith only [r,t,g]

theorem separa (h : Pasa m (J+1) p q y) (a : q*m≤p) (b : q≤2*p) :
    Pasa m J (2*p) q (2*y) ∨
    (y%3=2 ∧ Pasa m J (2*p-q) (3*q) ((2*y-1)/3)) := by
  obtain ⟨i,hi,x,rfl,g⟩ := h
  cases i with
  | zero => exact False.elim (a.not_gt (sin_pasos g))
  | succ i =>
    rw [Salidas.sumar,iterar,iterar]
    by_cases e : iterar i x%2=0
    · have z : 2*T (iterar i x)=iterar i x := by rw [T,ite_eq_left e];omega
      exact Or.inl ⟨i,by omega,x,z.symm,rama_par g e⟩
    · have z : 2*T (iterar i x)=3*iterar i x+1 := by rw [T,ite_eq_right e];omega
      exact Or.inr ⟨by omega,i,by omega,x,by omega,rama_impar g (by omega) b⟩

theorem potencial (h : 3*q≤p) :
    (p+3*q)^2*((2*p+8*q)^2+3*(2*p+3*q)^2) ≤
    (2*p+8*q)^2*(2*p+3*q)^2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  let extra := 72*q^4 + 420*q^3*r + 141*q^2*r^2 + 12*q*r^3
  apply le_trans (Nat.le_add_right _ extra)
  exact le_of_eq (by unfold extra; ring)

theorem tercio (h : s%3≠0) (m a p q N J : ℕ) :
    ∃ b, casos (3*N) (fun t => (a+s*t)%3=2 ∧ Pasa m J p q ((2*(a+s*t)-1)/3)) ≤
         casos N (fun t => Pasa m J p q (b+2*s*t)) := by
  obtain ⟨i,_,e,d⟩ := cifra a h
  refine ⟨(2*(a+s*i)-1)/3,?_⟩
  apply card_le_card_of_injOn (fun t => t/3)
  · intro t ht
    simp only [mem_coe,lista,mem_filter,mem_range] at ht ⊢
    have u : t=i+3*(t/3) := by have := d _ ht.2.1;omega
    have z : (2*(a+s*t)-1)/3=(2*(a+s*i)-1)/3+2*s*(t/3) := by
      have f : a+s*t=a+s*i+3*(s*(t/3)) := by
        calc
          _ = a+s*(i+3*(t/3)) := congrArg (fun k => a+s*k) u
          _ = _ := by ring
      rw [mul_assoc 2 s]
      omega
    exact ⟨by omega,z ▸ ht.2.2⟩
  · intro t ht v hv eq
    simp only [mem_coe,lista,mem_filter,mem_range] at ht hv
    have j := d _ ht.2.1
    have k := d _ hv.2.1
    change t/3=v/3 at eq
    omega


theorem suma {U V R X : ℕ} (piso : 3*q≤p) (hq : 0<q)
    (c : R ≤ U+V)
    (ha : (2*p+3*q)^2*U ≤ X)
    (hb : (2*p+8*q)^2*V ≤ 3*X) :
    (p+3*q)^2*R ≤ X := by
  let A := (2*p+3*q)^2
  let B := (2*p+8*q)^2
  have u : B*A*R ≤ (B+3*A)*X := by
    have i := Nat.mul_le_mul_left B ha
    have j := Nat.mul_le_mul_left A hb
    have k := Nat.mul_le_mul_left (B*A) c
    change B*(A*U) ≤ _ at i
    change A*(B*V) ≤ _ at j
    linarith only [i,j,k]
  have l : (p+3*q)^2*(B+3*A) ≤ B*A := potencial piso
  apply Nat.le_of_mul_le_mul_left _ (show 0<B*A by unfold B A;positivity)
  calc
    _ = (p+3*q)^2*(B*A*R) := by ring
    _ ≤ (p+3*q)^2*((B+3*A)*X) := Nat.mul_le_mul_left _ u
    _ = ((p+3*q)^2*(B+3*A))*X := (mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ l

theorem cuenta (p J a N : ℕ) (hm : 3≤m) (hq : 0<q) (hs : s%3≠0) (hn : 3^J ∣ N) :
    (p+3*q)^2*casos N (fun t => Pasa m J p q (a+s*t)) ≤ (q*m+3*q)^2*N := by
  induction J generalizing p a s q N with
  | zero =>
    by_cases b : p≤q*m
    · exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right b _) _) (topeN _ _)
    · have e : casos N (fun t => Pasa m 0 p q (a+s*t))=0 := by
        apply ninguna
        rintro t _ ⟨d,h,x,_,g⟩
        have u := sin_pasos (show Gana 0 x m p q by rwa [show 0=d by omega])
        omega
      rw [e,mul_zero];omega
  | succ J ih =>
    by_cases b : p ≤ q*m
    · exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right b _) _) (topeN _ _)
    have c : 3*q≤p := by
      have := Nat.mul_le_mul_left q hm
      omega
    obtain ⟨n,h⟩ : ∃ n,N=3*n ∧ 3^J ∣ n := by
      obtain ⟨u,rfl⟩ := hn
      exact ⟨3^J*u,by ring,u,rfl⟩
    obtain ⟨rfl,hdiv⟩ := h
    have d : (2*s)%3≠0 := by omega
    have ha := ih (2*p) (2*a) (3*n) hq d (dvd_mul_of_dvd_right hdiv _)
    obtain ⟨z,hz⟩ := tercio hs m a (2*p-q) (3*q) n J
    have hb := ih (2*p-q) z n (show 0<3*q by omega) d hdiv
    rw [show 2*p-q+3*(3*q)=2*p+8*q by omega,
      show (3*q*m+3*(3*q))^2*n=3*((q*m+3*q)^2*(3*n)) by ring] at hb
    apply suma c hq _ ha hb
    apply le_trans _ (Nat.add_le_add_left hz _)
    apply CuentaRamas.union
    intro t _ ht
    have g := separa ht (by omega) (by omega)
    rw [mul_assoc 2 s t,←mul_add 2 a]
    exact g

end CuentaAfin
#print axioms CuentaAfin.potencial
#print axioms CuentaAfin.cuenta
