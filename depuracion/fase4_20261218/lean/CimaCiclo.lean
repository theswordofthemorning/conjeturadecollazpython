import MinimoCima

/- Dos efectos contrarios del precio en el reloj de llegada a menor.
   Una vuelta da vecinos con reloj acotado. Las bandas libres a fechas
   sin tope excluyen aun los pases directos de cualquier precisión. -/
namespace CimaCiclo
open Salidas Reinicios PrecioLibre MinimoCima

def visita (x j : Nat) :=
    ∃ y d, 0<y ∧ y<x ∧ iterar d y=iterar j x

def repeticion (x : Nat) :=
    ∃ i c, 0<c ∧ iterar (i+c) x=iterar i x

def inmejorable (x : Nat) :=
    0<x ∧ ∀ j u, ¬pase j (peso j x) u x (iterar j x)

def frecuente (x : Nat) :=
    ∀ n, ∃ j, n≤j ∧ ∀ u, BandasLibres.libre j (peso j x) u x (iterar j x)

theorem impar (p : Nat) : 3^p%2=1 := by
  induction p with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem estricto {x i c : Nat} (p : 0<x) (h : 0<c)
    (r : iterar (i+c) x=iterar i x) : 3^peso (i+c) x<2^c*3^peso i x := by
  rw [sumar] at r
  have a:=GiroMinimo.piso c (iterar i x)
  rw [r] at a
  have b:=Nat.le_of_mul_le_mul_right a (IntervaloVisita.sigue i x p)
  have d : 3^peso c (iterar i x) ≠ 2^c := by
    intro e
    have := impar (peso c (iterar i x))
    obtain ⟨l,g⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rw [e,g,Nat.pow_succ] at this
    omega
  rw [IntervaloVisita.suma,Nat.pow_add,Nat.mul_comm (3^peso i x)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_ne b d) (Nat.pow_pos (by decide))

theorem vecinos {x i c : Nat} (p : 0<x) (h : 0<c)
    (r : iterar (i+c) x=iterar i x) (q : Nat) (a : 0<q) :
    visita (x+2^(i+c)*q) (i+c) := by
  let b:=3^peso c (iterar i x)
  have t : b<2^c := by
    have u := estricto p h r
    rw [IntervaloVisita.suma,Nat.pow_add,Nat.mul_comm (3^peso i x)] at u
    exact Nat.lt_of_mul_lt_mul_right u
  refine ⟨x+2^i*(b*q),i,by omega,?_,?_⟩
  · rw [Nat.pow_add,Nat.mul_assoc]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right t a) (Nat.pow_pos (by decide))) _
  rw [(alzar _ _ _).1,(alzar _ _ _).1,r,IntervaloVisita.suma,Nat.pow_add,Nat.mul_assoc]

theorem obstruye {x i c : Nat} (p : 0<x) (h : 0<c)
    (r : iterar (i+c) x=iterar i x) : ¬inmejorable x := by
  intro t
  have a:=Nat.mul_lt_mul_of_pos_left (estricto p h r) (Nat.pow_pos (n:=i) (by decide : 0<2))
  rw [←Nat.mul_assoc,←Nat.pow_add] at a
  exact t.2 (i+c) (peso i x)
    ⟨i,x,r.symm,by omega,Nat.le_of_lt a,fun g=>(Nat.ne_of_lt a g).elim⟩

theorem conserva {x : Nat} (p : 0<x) (a : frecuente x) : inmejorable x := by
  refine ⟨p,?_⟩
  intro j u v
  obtain ⟨d,h,b⟩:=a j
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  have z:=PrecioLibre.sigue v k
  rw [←IntervaloVisita.suma,←sumar] at z
  exact b u 0 _ ⟨1,by decide,by decide,by simp⟩ z

theorem visita_final {x j u : Nat} (p : 0<x)
    (h : pase j (peso j x) u x (iterar j x)) :
    ∃ b N, ∀ q, N≤q → visita (x+2^j*(3^b*q)) j := by
  obtain ⟨d,y,e,_,r,s⟩:=h
  have py : 0<y := by
    have z:=IntervaloVisita.sigue j x p
    apply Nat.pos_of_ne_zero
    intro f
    subst y
    rw [BandasLibres.cero] at e
    omega
  refine ⟨peso d y,y+1,?_⟩
  intro q hq
  refine ⟨y+2^d*(3^peso j x*q),d,by omega,?_,?_⟩
  · rw [←Nat.mul_assoc,←Nat.mul_assoc]
    rcases Nat.eq_or_lt_of_le r with g|g
    · rw [g]
      exact Nat.add_lt_add_right (s g) _
    have t:=Nat.mul_le_mul_right q g
    rw [Nat.succ_mul] at t
    omega
  rw [(alzar _ _ _).1,(alzar _ _ _).1,e,Nat.mul_left_comm]

theorem alguno (B : Nat) (f : Nat → Nat → Prop)
    (a : ∀ n, ∃ x, x<B ∧ ∃ j, n≤j ∧ f x j) :
    ∃ x, x<B ∧ ∀ n, ∃ j, n≤j ∧ f x j := by
  induction B with
  | zero =>
    obtain ⟨x,r,_⟩:=a 0
    omega
  | succ B ih =>
    by_cases c : ∀ n, ∃ j, n≤j ∧ f B j
    · exact ⟨B,by omega,c⟩
    have v : ∃ n, ¬∃ j, n≤j ∧ f B j := Classical.not_forall.mp c
    obtain ⟨m,t⟩:=v
    have u : ∀ n, ∃ x, x<B ∧ ∃ j, n≤j ∧ f x j := by
      intro n
      obtain ⟨x,b,j,r,p⟩:=a (m+n)
      have z : x≠B := by
        intro e
        subst x
        exact t ⟨j,by omega,p⟩
      exact ⟨x,by omega,j,by omega,p⟩
    obtain ⟨x,p,h⟩:=ih u
    exact ⟨x,by omega,h⟩

def cumbre (x j : Nat) :=
  ∃ k, 0<k ∧ minimo (3^k-1) x j

theorem acotadas {B : Nat}
    (a : ∀ k, 0<k → ∃ y d, 0<y ∧ 3^k-1≤iterar d y ∧ num y d≤B*den y d) :
    ∃ x, x<B ∧ inmejorable x ∧ ¬repeticion x ∧ frecuente x ∧
      ∀ n, ∃ j, n≤j ∧ cumbre x j := by
  have b : ∀ n, ∃ x, x<B ∧ ∃ j, n≤j ∧ cumbre x j := by
    intro n
    obtain ⟨y,d,p,g,c⟩:=a (n+1) (by omega)
    obtain ⟨x,j,l,_,_,m,_⟩:=alturas (n+1) (by omega)
    have t:=Nat.le_trans (origen l p g) c
    rw [Nat.mul_comm (den y d)] at t
    exact ⟨x,Nat.le_of_mul_le_mul_right t (positivo y d),j,by omega,n+1,by omega,l⟩
  obtain ⟨x,t,p⟩:=alguno B cumbre b
  obtain ⟨_,_,_,_,v⟩:=p 0
  have u : frecuente x := by
    intro n
    obtain ⟨j,h,k,w,g⟩:=p n
    have c : 0<3^k-1 := by
      have := Nat.one_lt_pow (Nat.ne_of_gt w) (by decide : 1<3)
      omega
    exact ⟨j,h,prohibe c g⟩
  have r:=conserva v.1 u
  refine ⟨x,t,r,?_,u,p⟩
  rintro ⟨i,c,h,e⟩
  exact obstruye v.1 h e r

#print axioms estricto
#print axioms vecinos
#print axioms obstruye
#print axioms conserva
#print axioms visita_final
#print axioms acotadas
end CimaCiclo
