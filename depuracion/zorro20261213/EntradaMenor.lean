/- Una racha de x y cifras ternarias nulas de k excluyen, al mismo tiempo,
   los dos extremos de todas las consultas menores. -/
import Triangulo

namespace EntradaMenor
open Salidas

def Forma (q m : Nat) :=
  (q=1 ∧ m=1) ∨ (q=3 ∧ m=2) ∨ (9≤q ∧ 1≤m ∧ 2*m≤q)

theorem formaPotencia {i a v : Nat} (h : iterar i a+1=3^i*v) :
    ∃ q m, (∃ w, q=3^w) ∧ Forma q m ∧ a+m=q*(2^i*v) := by
  induction i generalizing a v with
  | zero =>
    simp only [iterar, Nat.pow_zero, Nat.one_mul] at h
    exact ⟨1,1,⟨0,rfl⟩,Or.inl ⟨rfl,rfl⟩,by simp [h]⟩
  | succ i ih =>
    rw [abrir,Nat.pow_succ, Nat.mul_assoc] at h
    obtain ⟨q,m,⟨w,r⟩,f,e⟩ := ih h
    rw [Nat.mul_left_comm (2^i),Nat.mul_left_comm q] at e
    rw [Nat.pow_succ',Nat.mul_assoc]
    unfold Forma at f
    unfold T at e
    split at e
    · refine ⟨3*q,2*m,⟨w+1,by rw [Nat.pow_succ',r]⟩,?_,?_⟩
      · unfold Forma; omega
      · rw [Nat.mul_assoc, Nat.mul_left_comm q]; omega
    · refine ⟨q,(2*m+1)/3,⟨w,r⟩,?_,?_⟩
      · unfold Forma; omega
      · rw [Nat.mul_left_comm q]; omega

theorem forma {i a v : Nat} (h : iterar i a+1=3^i*v) :
    ∃ q m, Forma q m ∧ a+m=q*(2^i*v) := by
  obtain ⟨q,m,_,f,e⟩ := formaPotencia h
  exact ⟨q,m,f,e⟩

def Margen (k b a : Nat) :=
  b+3*((b+1)*k)≤a ∧ (b=4 → 4+18*k≤a) ∧ (b=5 → 5+24*k≤a) ∧
  (b=8 → 8+36*k≤a) ∧ (b=10 → 10+48*k≤a) ∧ (b=20 → 20+96*k≤a)

theorem margen {k b a : Nat} (p : b%2=a%2) (h : Margen k (T b) (T a)) :
    Margen k b a := by
  have s : b+3*((b+1)*k)≤a := by
    have c := h.1
    by_cases e : b%2=0
    · have g : b+2=2*(T b+1) := by unfold T; split <;> omega
      have d := congrArg (fun z => z*k) g
      change (b+2)*k=2*(T b+1)*k at d
      rw [Nat.mul_assoc, show b+2=b+1+1 by omega, Nat.add_mul, Nat.one_mul] at d
      have r : a=2*T a ∧ b=2*T b := by unfold T; split <;> omega
      omega
    · have g : 3*(b+1)=2*(T b+1) := by unfold T; split <;> omega
      have d := congrArg (fun z => z*k) g
      change 3*(b+1)*k=2*(T b+1)*k at d
      rw [Nat.mul_assoc,Nat.mul_assoc] at d
      have r : 3*a+1=2*T a ∧ 3*b+1=2*T b := by unfold T; split <;> omega
      omega
  refine ⟨s,?_,?_,?_,?_,?_⟩ <;> intro e <;> subst b
  · have r := h.1
    change 2+3*(3*k)≤T a at r
    unfold T at r; split at r <;> omega
  · have r := h.2.2.2.1 rfl
    unfold T at r; split at r <;> omega
  · have r := h.2.1 rfl
    unfold T at r; split at r <;> omega
  · have r := h.2.2.1 rfl
    unfold T at r; split at r <;> omega
  · have r := h.2.2.2.2.1 rfl
    unfold T at r; split at r <;> omega

theorem quitar {d k a u n c : Nat} (e : iterar d a=u+3^(d+c)*n)
    (p : 0<u) (z : Margen k u (iterar d a)) :
    ∃ b m, 0<b ∧ a=b+3^c*m ∧ Margen k b a := by
  induction d generalizing a c with
  | zero =>
    simp only [iterar,Nat.zero_add] at e
    exact ⟨u,n,p,e,z⟩
  | succ d ih =>
    rw [abrir,show d.succ+c=d+(c+1) by omega] at e
    obtain ⟨b,m,h,r,s⟩ := ih e z
    rw [Nat.pow_succ',Nat.mul_assoc] at r
    by_cases l : a%2=0
    · have j : a=2*T a := by unfold T; split <;> omega
      refine ⟨2*b,6*m,by omega,?_,margen (by omega) ?_⟩
      · rw [Nat.mul_left_comm]; omega
      · rw [paso (x:=2*b) b (by omega)]
        exact s
    · have j : 3*a+1=2*T a := by unfold T; split <;> omega
      refine ⟨(2*b-1)/3,2*m,by omega,?_,margen (by omega) ?_⟩
      · rw [Nat.mul_left_comm]; omega
      · rw [paso (x:=(2*b-1)/3) b (by omega)]
        exact s

def Saldo (k a : Nat) := 6*k+1≤a ∧
  ∀ l, l<k → a≠9*l+2 ∧ a≠81*l+20

theorem saldo {k b m a : Nat} (h : 0<b) (e : a=b+27*m) (p : Margen k b a) :
    Saldo k a := by
  have s := p.1
  have c := Nat.mul_le_mul_right k (show 2≤b+1 by omega)
  refine ⟨by omega,?_⟩
  intro l hl
  constructor
  · intro g
    have d := Nat.mul_le_mul_right k (show 3≤b+1 by omega)
    omega
  · intro g
    by_cases t : b=20
    · have v := p.2.2.2.2.2 t
      omega
    · have d := Nat.mul_le_mul_right k (show 27≤b+1 by omega)
      omega

theorem posterior {k i d a v : Nat} (e : 9*k+2+1=2^i*v) (c : 3^(d+1) ∣ k)
    (h : iterar (d+i) a=iterar i (9*k+2)) : Saldo k a := by
  rw [sumar] at h
  obtain ⟨q,m,f,r⟩ := forma (show iterar i (iterar d a)+1=3^i*v by
    rw [h]; exact Triangulo.racha _ _ _ e)
  rw [← e,show 9*k+2+1=9*k+3 by omega,Nat.mul_add,Nat.mul_left_comm q (9:Nat),
      Nat.mul_comm q 3] at r
  unfold Forma at f
  let u := 3*q-m
  have b : u=2 ∨ u=7 ∨ 20<u := by unfold u; omega
  have t : u+1≤3*q := by unfold u; omega
  have g : iterar d a=u+9*(q*k) := by unfold u; omega
  have z : Margen k u (iterar d a) := by
    have y := Nat.mul_le_mul_right k t
    rw [Nat.mul_assoc] at y
    unfold Margen; omega
  obtain ⟨p,w⟩ := c
  have x : iterar d a=u+3^(d+3)*(q*p) := by
    rw [g,w,show d+3=(d+1)+2 by omega,Nat.pow_add 3 (d+1),Nat.mul_comm (3^(d+1)) (3^2),
        Nat.mul_assoc (3^2),Nat.mul_left_comm q (3^(d+1))]
  obtain ⟨b',m',hb,ha,hz⟩ := quitar x (by omega) z
  exact saldo hb ha hz

theorem tres {n v : Nat} (h : 3 ∣ 2^n*v) : 3 ∣ v := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    apply ih
    omega

theorem anterior {k j d a v : Nat} (e : 9*k+2+1=2^(j+(d+1))*v)
    (h : iterar j a=iterar (j+(d+1)) (9*k+2)) : Saldo k a := by
  have dv := tres (n:=j+(d+1)) (v:=v) (by omega)
  have z : iterar j a+1=3^j*(3^(d+1)*v) := by
    rw [h,Triangulo.racha _ _ _ e,Nat.pow_add,Nat.mul_assoc]
  obtain ⟨q,m,f,r⟩ := forma z
  let b := 2^j*(3^(d+1)*v)
  change a+m=q*b at r
  have p : 9*k+3≤b := by
    rw [Nat.pow_add,Nat.mul_assoc] at e
    have l := Nat.mul_le_mul_left (2^j) (Nat.mul_le_mul_right v
      (Nat.pow_le_pow_left (by decide : 2≤3) (d+1)))
    unfold b; omega
  have s : 9 ∣ b := by
    obtain ⟨w,rw'⟩ := dv
    unfold b
    rw [rw',Nat.pow_succ,Nat.mul_assoc (3^d),← Nat.mul_assoc 3 3,
        Nat.mul_left_comm (3^d),Nat.mul_left_comm (2^j)]
    exact ⟨_,rfl⟩
  unfold Saldo
  rcases f with ⟨l,t⟩ | ⟨l,t⟩ | ⟨l,t,u⟩
  · rw [l,Nat.one_mul] at r
    constructor
    · omega
    · intro i hi; omega
  · rw [l] at r
    constructor
    · omega
    · intro i hi; omega
  · have c := Nat.mul_le_mul_left q p
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm q 3] at c
    have g := Nat.mul_le_mul_right k l
    constructor
    · omega
    · intro i hi; omega

theorem barrera {k i j a v m : Nat} (e : 9*k+2+1=2^i*v)
    (c : 3^(m+1) ∣ k) (l : j≤i+m) (h : iterar j a=iterar i (9*k+2)) :
    Saldo k a := by
  by_cases b : i≤j
  · have p : 3^(j-i+1) ∣ k := Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : j-i+1≤m+1)) c
    exact posterior e p (by rw [show j-i+i=j by omega]; exact h)
  · rw [show i=j+((i-j-1)+1) by omega] at e h
    exact anterior e h

#print axioms forma
#print axioms margen
#print axioms quitar
#print axioms saldo
#print axioms posterior
#print axioms anterior
#print axioms barrera
end EntradaMenor
