import BandasLibres

/- Un visitante que se incorpora durante n unos equivale a un pase
   a una banda cuyo desplazamiento llega a 1 por (3m-1)/2 usando
   exactamente h pasos pares. -/
namespace ReflejoUnos
open Salidas Reinicios PrecioLibre FinDeRacha
open UltimoImpar (F seguir imp)

def vuelve (n h M : Nat) := seguir n M=1 ∧ h+(imp n M).length=n

theorem longitud (n M : Nat) : (imp n M).length≤n := by
  induction n generalizing M with
  | zero => simp [imp]
  | succ n ih =>
    have := ih (F M)
    rw [imp]
    split
    · omega
    rw [List.length_cons]
    omega

theorem paso (n h M : Nat) :
    vuelve (n+1) h M ↔ ∃ k, k+1=h+M%2 ∧ vuelve n k (F M) := by
  unfold vuelve
  rw [seguir,imp]
  split
  · rename_i r
    have := longitud n (F M)
    simp only [r]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨h-1,by omega,a,by omega⟩
    rintro ⟨k,e,a,b⟩
    exact ⟨a,by omega⟩
  · rename_i r
    rw [List.length_cons]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨h,by omega,a,by omega⟩
    rintro ⟨k,e,a,b⟩
    exact ⟨a,by omega⟩

theorem rango {n h M : Nat} (a : vuelve n h M) :
    1≤M ∧ M≤2^h ∧ (M=1 → h=0) := by
  induction n generalizing h M with
  | zero =>
    simp [vuelve,seguir,imp] at a
    simp [a]
  | succ n ih =>
    obtain ⟨k,e,b⟩:=(paso n h M).mp a
    obtain ⟨l,r,c⟩:=ih b
    unfold F at l r c
    by_cases p : M%2=0
    · simp only [p,ite_true] at l r c
      rw [show h=k+1 by omega, Nat.pow_succ]
      omega
    · simp only [p,ite_false] at l r c
      rw [show h=k by omega]
      omega

theorem avance {Z V M h : Nat} (p : Z%2=1) (e : V+M=3^h*(Z+1)) :
    V%2=M%2 ∧ ∀ k, k+1=h+M%2 → T V+F M=3^k*(T Z+1) := by
  have g : 2*(T Z+1)=3*(Z+1) := by unfold T; split <;> omega
  have m : (V+M)%2=0 := by
    rw [e,Nat.mul_mod,show (Z+1)%2=0 by omega,Nat.mul_zero]
  refine ⟨by omega,fun k r=>?_⟩
  have d : 2*(3^k*(T Z+1))=3^(k+1)*(Z+1) := by
    rw [Nat.mul_left_comm,g,Nat.pow_succ,Nat.mul_assoc]
  rcases Nat.mod_two_eq_zero_or_one M with a|a
  · rw [show k+1=h by omega] at d
    rw [show T V=V/2 by simp [T,show V%2=0 by omega],show F M=M/2 by simp [F,a]]
    omega
  rw [show k=h by omega,@Nat.pow_succ' 3 h,Nat.mul_assoc] at d
  rw [show k=h by omega,show T V=(3*V+1)/2 by simp [T,show V%2=1 by omega],
      show F M=(3*M-1)/2 by simp [F,a]]
  omega

def previo (n j w u x Z : Nat) :=
  ∃ h M V, vuelve n h M ∧ V+M=3^h*(Z+1) ∧ pase j (w+h) u x V

theorem un_paso {n j w u x Z : Nat} (a : 2^j<3^w) (p : Z%2=1) :
    previo (n+1) j w u x Z ↔ previo n (j+1) (w+1) u x (T Z) := by
  constructor
  · rintro ⟨h,M,V,t,e,s⟩
    obtain ⟨k,r,b⟩:=(paso n h M).mp t
    obtain ⟨i,l⟩:=avance p e
    refine ⟨k,F M,T V,b,l k r,?_⟩
    rw [show w+1+k=w+h+V%2 by omega]
    exact avanza s
  rintro ⟨k,N,V,b,f,d,y,r,q,g⟩
  subst V
  cases d with
  | zero =>
    have h:=g.1
    simp only [peso,Nat.pow_zero,Nat.one_mul,Nat.mul_one] at h
    exact False.elim (Nat.not_le_of_gt (BandasLibres.alto a)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h))
  | succ d =>
    rw [sumar] at f
    let U:=iterar d y
    change T U+N=3^k*(T Z+1) at f
    have t:=rango b
    have s:=BandasLibres.retrocede (U:=U) (h:=k) p ⟨N,t.1,t.2.1,f⟩
    let h:=k+1-U%2
    obtain ⟨M,_,_,e⟩:=s
    change U+M=3^h*(Z+1) at e
    obtain ⟨i,l⟩:=avance p e
    have r : k+1=h+M%2 := by unfold h; omega
    have eq : F M=N := Nat.add_left_cancel ((l k r).trans f.symm)
    refine ⟨h,M,U,(paso n h M).mpr ⟨k,r,eq.symm ▸ b⟩,e,d,y,rfl,?_⟩
    have u' : peso (d+1) y=peso d y+U%2 := by rw [IntervaloVisita.suma]; simp [peso,U]
    rw [u'] at q g
    refine ⟨by omega,?_⟩
    apply (precio_mas (m:=1) (b:=U%2)).mp
    rwa [show w+h+U%2=w+1+k by omega]

theorem equivalencia {n j w u x Z : Nat} (a : 2^j<3^w) (r : peso n Z=n) :
    pase (j+n) (w+n) u x (iterar n Z) ↔ previo n j w u x Z := by
  induction n generalizing j w Z with
  | zero =>
    constructor
    · exact fun e=>⟨0,1,Z,by simp [vuelve,seguir,imp],by simp,e⟩
    rintro ⟨h,M,V,b,f,s⟩
    simp [vuelve,seguir,imp] at b
    obtain ⟨rfl,rfl⟩:=b
    simpa using (show V=Z by simpa using f) ▸ s
  | succ n ih =>
    rw [peso] at r
    have := UltimoImpar.tope n (T Z)
    rw [un_paso a (by omega),show j+n.succ=j+1+n by omega,
        show w+n.succ=w+1+n by omega,iterar]
    exact ih (BandasLibres.alto a) (by omega)

#print axioms rango
#print axioms equivalencia
end ReflejoUnos
