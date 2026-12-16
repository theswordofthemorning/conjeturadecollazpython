/- Una ventana para el mínimo de un prefijo que alcanza una semilla.
   Todos los factores se representan por pares de naturales. -/
import InversaHuellas
namespace VentanasHuella
open Salidas VecinasPrefijo HuellaPrefijo InversaHuellas

theorem elegir (a i : Nat) :
    ∃ j, j≤i ∧ ∀ t, t≤i → iterar j a≤iterar t a := by
  induction i with
  | zero => exact ⟨0,by omega,fun t e => by rw [show t=0 by omega]; omega⟩
  | succ i ih =>
    obtain ⟨j,h,p⟩ := ih
    by_cases l : iterar j a≤iterar (i+1) a
    · refine ⟨j,by omega,?_⟩
      intro t e
      by_cases q : t=i+1
      · exact q.symm ▸ l
      exact p _ (by omega)
    refine ⟨i+1,by omega,?_⟩
    intro t e
    by_cases q : t=i+1
    · subst t; omega
    exact Nat.le_trans (by omega : iterar (i+1) a≤iterar j a) (p _ (by omega))

theorem techo (a i : Nat) : 2^i*(iterar i a+1)≤3^i*(a+1) := by
  induction i generalizing a with
  | zero => simp [iterar]
  | succ i ih =>
    have p : 2*(T a+1)≤3*(a+1) := by unfold T; split <;> omega
    have q := Nat.mul_le_mul_left (3^i) p
    rw [Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 3] at q
    rw [iterar,Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    have := ih (T a)
    omega

theorem sufijo {m i : Nat} (l : i≤m) (h : ∀ j, j≤i → m≤iterar j m) :
    ∃ p, p≤i ∧ 3^p*m≤2^i*iterar i m ∧ 2^i*iterar i m≤3^p*(m+i) := by
  induction i with
  | zero => exact ⟨0,by decide,by simp [iterar],by simp [iterar]⟩
  | succ i ih =>
    obtain ⟨p,g,u,v⟩ := ih (by omega) (fun j t => h j (by omega))
    have a := Nat.mul_le_mul_left (2^i) (h i (by omega))
    have b := Nat.mul_le_mul_left (3^p) (by omega : m+i≤2*m)
    rw [Nat.mul_left_comm] at b
    have c : 2^i≤2*3^p := by
      apply Nat.le_of_mul_le_mul_right (c:=m) _ (by omega)
      rw [Nat.mul_assoc]
      omega
    rw [sumar,show iterar 1 (iterar i m)=T (iterar i m) by rfl,Nat.pow_succ,Nat.mul_assoc]
    by_cases e : iterar i m%2=0
    · have d : 2*T (iterar i m)=iterar i m := by unfold T; split <;> omega
      rw [d]
      exact ⟨p,by omega,u,Nat.le_trans v (Nat.mul_le_mul_left _ (by omega))⟩
    have d : 2*T (iterar i m)=3*iterar i m+1 := by unfold T; split <;> omega
    rw [d,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 3]
    refine ⟨p+1,by omega,?_,?_⟩
    · rw [Nat.pow_succ',Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 3 u) (Nat.le_add_right _ _)
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.add_succ,Nat.mul_succ]
    omega

theorem factor {a b : Nat} (h : Baja a b) :
    ∃ u v w r : Nat, u≤1 ∧ v≤1 ∧ w≤2 ∧ r≤1 ∧
      2^w*3^r*(b-1)≤2^u*3^v*(a-1) ∧ 2^u*3^v*(a+1)≤2^w*3^r*(b+1) := by
  rcases h with ⟨_,_⟩|⟨_,_,_⟩|⟨_,_⟩|⟨_,_,_,_⟩
  · exact ⟨0,0,1,0,by simp; omega⟩
  · exact ⟨0,1,2,0,by simp; omega⟩
  · exact ⟨1,0,0,1,by simp; omega⟩
  exact ⟨0,0,1,0,by simp; omega⟩

theorem juntar {a b c p q r s : Nat} (u : p*b≤q*a) (v : r*c≤s*b) :
    p*r*c≤q*s*a := by
  rw [Nat.mul_assoc,Nat.mul_comm q,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left p v)
    (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left s u)

theorem cadena {a b n : Nat} (h : Camino a n b) :
    ∃ u v w r : Nat, u≤n ∧ v≤n ∧ w≤2*n ∧ r≤n ∧
      2^w*3^r*(b-1)≤2^u*3^v*(a-1) ∧ 2^u*3^v*(a+1)≤2^w*3^r*(b+1) := by
  induction h with
  | fin a => exact ⟨0,0,0,0,by simp⟩
  | paso h _ ih =>
    obtain ⟨u,v,w,r,l,g,t,o,e,f⟩ := factor h
    obtain ⟨i,j,k,m,p,q,x,y,d,b⟩ := ih
    refine ⟨u+i,v+j,w+k,r+m,by omega,by omega,by omega,by omega,?_,?_⟩
    · have z := juntar e d
      simp only [Nat.pow_add]
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using z
    have z := juntar b f
    simp only [Nat.pow_add]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using z

theorem ampliar {a b i j : Nat} (e : 2^i*a≤3^i*b) (g : i≤j) :
    2^j*a≤3^j*b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_comm,Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) e

theorem acortar {a b i j : Nat} (e : 4^j*a≤3^j*b) (g : i≤j) :
    4^i*a≤3^i*b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_comm,Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc] at e
  apply Nat.le_of_mul_le_mul_left (c:=3^t) _ (Nat.pow_pos (by decide))
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)) e

theorem alto {m i n s H : Nat} (h : i≤H) (g : 0<m)
    (p : Camino (iterar i m) n s) : 4^n*(2^H*(s-1))≤3^n*(3^H*(m+1)) := by
  have u : 0<iterar i m := by
    clear p h
    induction i generalizing m with
    | zero => exact g
    | succ i ih =>
      exact ih (by unfold T; split <;> omega)
  have a := (cota u p).2.2
  have b := ampliar (techo m i) h
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) b)

def Ventana (m H n s : Nat) :=
    ∃ u v w r : Nat, u≤n ∧ v≤H+n ∧ w≤H+2*n ∧ r≤n ∧
      2^w*3^r*(s-1)≤2^u*3^v*(m+H) ∧ 2^u*3^v*m≤2^w*3^r*(s+1)

theorem ventana {m H i n s : Nat} (h : i≤H) (g : H≤m)
    (l : ∀ j, j≤i → m≤iterar j m) (f : Camino (iterar i m) n s) :
    Ventana m H n s := by
  obtain ⟨p,t,a,b⟩ := sufijo (Nat.le_trans h g) l
  obtain ⟨u,v,w,r,j,k,d,e,c,q⟩ := cadena f
  have b' : 2^i*(iterar i m-1)≤3^p*(m+H) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by omega))
      (Nat.le_trans b (Nat.mul_le_mul_left _ (by omega)))
  have a' : 3^p*m≤2^i*(iterar i m+1) := Nat.le_trans a (Nat.mul_le_mul_left _ (by omega))
  refine ⟨u,v+p,w+i,r,j,by omega,by omega,e,?_,?_⟩
  · simp only [Nat.pow_add]
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using juntar b' c
  simp only [Nat.pow_add]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using juntar q a'

theorem necesario {a H y b L : Nat} (g : 0<a) (l : a≤y) (h : Huella H a b)
    (grande : ∀ s, Inicio b s → 3^H*H<2^H*(s-1))
    (corto : ∀ s, Inicio b s →
      3^(L+1)*(3^H*(y+1))<4^(L+1)*(2^H*(s-1))) :
    ∃ j i n s, j+i≤H ∧ n≤L ∧ Inicio b s ∧
      (∀ t, t≤j+i → iterar j a≤iterar t a) ∧
      Camino (iterar i (iterar j a)) n s ∧ Ventana (iterar j a) H n s := by
  obtain ⟨r,o,n,s,p,d⟩ := h
  have z := ultimo.mp d
  obtain ⟨j,v,w⟩ := elegir a r
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [sumar] at p
  have t : iterar j a≤y := Nat.le_trans (w 0 (Nat.zero_le _)) l
  have b' : 0<iterar j a := by
    suffices u : ∀ x k, 0<x → 0<iterar k x from u _ _ g
    intro x k
    induction k generalizing x with
    | zero => exact fun h => h
    | succ k ih =>
      intro r
      exact ih (T x) (by unfold T; split <;> omega)
  have q := alto (H:=H) (by omega : i≤H) b' p
  have c : H≤iterar j a := by
    have u := acortar q (Nat.zero_le _)
    simp only [Nat.pow_zero,Nat.one_mul] at u
    have := grande s z
    apply Nat.le_of_not_lt
    intro e
    have := Nat.mul_le_mul_left (3^H) (by omega : iterar j a+1≤H)
    omega
  have e : n≤L := by
    apply Nat.le_of_not_lt
    intro a'
    have u := acortar q (by omega : L+1≤n)
    have := Nat.mul_le_mul_left (3^(L+1)) (Nat.mul_le_mul_left (3^H)
      (by omega : iterar j a+1≤y+1))
    have := corto s z
    omega
  refine ⟨j,i,n,s,o,e,z,w,p,ventana (by omega) c ?_ p⟩
  intro t' h'
  rw [← sumar]
  exact w _ (by omega)

open InduccionVecinas RaicesGrafo

def Posible (k H L m i : Nat) :=
    ∃ n s b, n≤L ∧ Objetivo k H b ∧ Inicio b s ∧
      (∀ t, t≤i → m≤iterar t m) ∧ Camino (iterar i m) n s ∧ Ventana m H n s

theorem excluir {k H L : Nat} (g : 0<k)
    (grande : ∀ b s, Objetivo k H b → Inicio b s → 3^H*H<2^H*(s-1))
    (corto : ∀ b s, Objetivo k H b → Inicio b s →
      3^(L+1)*(3^H*(81*k-61+1))<4^(L+1)*(2^H*(s-1)))
    (sinOrigen : ∀ m i, m≤81*k-61 → i≤H → Posible k H L m i →
      ∀ l a j, l<k → Lado l a → j+i≤H → iterar j a=m →
      (∀ t, t≤j → m≤iterar t a) → False) : Doble k H := by
  have paso : ∀ z, Lado k z → ¬Apoyada k H z := by
    rintro z w ⟨l,a,x,u,b,p,r⟩
    have q : Objetivo k H b := by
      rcases w with rfl|rfl
      · exact Or.inl p
      exact Or.inr p
    have e : 0<a ∧ a≤81*k-61 := by unfold Lado at u; omega
    obtain ⟨j,i,n,s,o,v,c,d,h,f⟩ :=
      necesario e.1 e.2 r (fun _ => grande _ _ q) (fun _ => corto _ _ q)
    have ml : iterar j a≤81*k-61 := Nat.le_trans (d 0 (by omega)) e.2
    have pos : Posible k H L (iterar j a) i := by
      refine ⟨n,s,b,v,q,c,?_,h,f⟩
      intro t ht
      rw [← sumar]
      exact d _ (by omega)
    exact sinOrigen _ _ ml (by omega) pos l a j x u o rfl (fun _ ht => d _ (by omega))
  exact ⟨paso _ (Or.inl rfl),paso _ (Or.inr rfl)⟩

#print axioms excluir
#print axioms sufijo
#print axioms cadena
#print axioms ventana
#print axioms necesario
end VentanasHuella
