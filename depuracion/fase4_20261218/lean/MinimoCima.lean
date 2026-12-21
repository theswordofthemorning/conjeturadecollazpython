import BandasLibres

/- Minimizar 2^j(T^j x+1)/3^w entre todas las llegadas a una altura.
   En el empate se prefiere el menor origen. -/
namespace MinimoCima
open Salidas Reinicios BandasLibres PrecioLibre

def num (x j : Nat) := 2^j*(iterar j x+1)
def den (x j : Nat) := 3^peso j x

def antes (x j y d : Nat) :=
    num x j*den y d≤num y d*den x j ∧
    (num x j*den y d=num y d*den x j → x≤y)

def minimo (u x j : Nat) :=
    0<x ∧ u≤iterar j x ∧
      ∀ y d, 0<y → u≤iterar d y → antes x j y d

theorem positivo (x j : Nat) : 0<den x j := Nat.pow_pos (by decide)

theorem total (x j y d : Nat) : antes x j y d ∨ antes y d x j := by
  unfold antes
  omega

theorem transitivo {x j y d z k : Nat} (a : antes x j y d) (b : antes y d z k) :
    antes x j z k := by
  have p:=Nat.mul_le_mul_right (den z k) a.1
  have q:=Nat.mul_le_mul_right (den x j) b.1
  rw [Nat.mul_right_comm (num x j)] at p
  rw [Nat.mul_right_comm (num y d),Nat.mul_right_comm (num z k)] at q
  refine ⟨Nat.le_of_mul_le_mul_right (Nat.le_trans p q) (positivo y d),?_⟩
  intro r
  rw [r] at p
  have c:=Nat.le_antisymm p q
  have e:=Nat.eq_of_mul_eq_mul_right (positivo z k)
    (show num x j*den y d*den z k=num y d*den x j*den z k by
      rw [Nat.mul_right_comm (num x j),r,c])
  have f:=Nat.eq_of_mul_eq_mul_right (positivo x j)
    (show num y d*den z k*den x j=num z k*den y d*den x j by
      rw [Nat.mul_right_comm (num y d),Nat.mul_right_comm (num z k),c])
  exact Nat.le_trans (a.2 e) (b.2 f)

theorem paso (z : Nat) : 3^(z%2)*(z+1)≤2*(T z+1) := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one z with a|a <;> rw [a] <;> simp <;> omega

theorem piso (x k : Nat) : den x k*(x+1)≤num x k := by
  unfold den num
  induction k generalizing x with
  | zero => simp [peso,iterar]
  | succ k ih =>
    rw [peso,iterar,Nat.pow_add,Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_comm (3^(x%2)),
        Nat.mul_assoc (3^peso k (T x))]
    have t:=Nat.mul_le_mul_left (3^peso k (T x)) (paso x)
    rw [Nat.mul_left_comm _ 2] at t
    exact Nat.le_trans t (Nat.mul_le_mul_left 2 (ih (T x)))

theorem crece {x j d : Nat} (h : j≤d) : antes x j x d := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  refine ⟨?_,fun _=>Nat.le_refl _⟩
  unfold num den
  rw [sumar,IntervaloVisita.suma,Nat.pow_add,Nat.pow_add]
  calc
    _ = (2^j*3^peso j x)*(den (iterar j x) k*(iterar j x+1)) := by unfold den; ac_rfl
    _ ≤ (2^j*3^peso j x)*num (iterar j x) k := Nat.mul_le_mul_left _ (piso _ _)
    _ = _ := by unfold num; ac_rfl

theorem primera {u y : Nat} (h : ∃ j,u≤iterar j y) :
    ∃ j,u≤iterar j y ∧ ∀ k,u≤iterar k y → j≤k := by
  obtain ⟨n,q⟩:=h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : ∃ k,k<n ∧ u≤iterar k y
    · obtain ⟨k,p,b⟩:=a
      exact ih k p b
    exact ⟨n,q,fun k p=>Nat.le_of_not_gt (fun v=>a ⟨k,v,p⟩)⟩


theorem tramo (u : Nat) (hu : 0<u) (n : Nat) :
    ∃ x j, 0<x ∧ u≤iterar j x ∧ antes x j u 0 ∧
      ∀ y≤n, 0<y → ∀ d, u≤iterar d y → antes x j y d := by
  induction n with
  | zero =>
    exact ⟨u,0,hu,Nat.le_refl _,⟨Nat.le_refl _,fun _=>Nat.le_refl _⟩,by intros; omega⟩
  | succ n ih =>
    obtain ⟨x,j,h,t,a,r⟩:=ih
    by_cases v : ∃ d, u≤iterar d (n+1)
    · obtain ⟨l,f,g⟩:=primera v
      rcases total x j (n+1) l with b|b
      · refine ⟨x,j,h,t,a,?_⟩
        intro y k p d e
        rcases Nat.eq_or_lt_of_le k with m|m
        · subst y
          exact transitivo b (crece (g d e))
        exact r y (by omega) p d e
      refine ⟨n+1,l,by omega,f,transitivo b a,?_⟩
      intro y k p d e
      rcases Nat.eq_or_lt_of_le k with m|m
      · subst y
        exact crece (g d e)
      exact transitivo b (r y (by omega) p d e)
    refine ⟨x,j,h,t,a,?_⟩
    intro y k p d e
    rcases Nat.eq_or_lt_of_le k with m|m
    · subst y
      exact (v ⟨d,e⟩).elim
    exact r y (by omega) p d e

theorem existe (u : Nat) (hu : 0<u) : ∃ x j, minimo u x j := by
  obtain ⟨x,j,h,t,a,r⟩:=tramo u hu u
  refine ⟨x,j,h,t,?_⟩
  intro y d p e
  rcases Nat.le_total y u with k|k
  · exact r y k p d e
  have g : antes u 0 y 0 := by
    simp only [antes,num,den,peso,iterar,Nat.pow_zero,Nat.one_mul,Nat.mul_one]
    omega
  exact transitivo (transitivo a g) (crece (Nat.zero_le _))

theorem origen {u x j y d : Nat} (a : minimo u x j) (p : 0<y) (m : u≤iterar d y) :
    den y d*(x+1)≤num y d := by
  have b:=(a.2.2 y d p m).1
  apply Nat.le_of_mul_le_mul_right _ (positivo x j)
  rw [Nat.mul_right_comm,Nat.mul_comm (den y d), Nat.mul_right_comm (den x j)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (piso x j)) b

theorem encima {h Z V : Nat} (a : banda h Z V) :
    Z≤V ∧ V+1≤3^h*(Z+1) := by
  obtain ⟨m,p,q,r⟩:=a
  have g:=Nat.pow_le_pow_left (by decide : 2≤3) h
  have k:=Nat.mul_le_mul_right Z (Nat.one_le_pow h 3 (by decide))
  rw [Nat.one_mul] at k
  rw [Nat.mul_add,Nat.mul_one] at r ⊢
  omega

theorem prohibe {u x j : Nat} (h : 0<u) (a : minimo u x j)
    (b : Nat) : libre j (peso j x) b x (iterar j x) := by
  rintro k V m ⟨d,y,e,_,r,s⟩
  subst V
  obtain ⟨c,t⟩:=encima m
  have g:=Nat.le_trans a.2.1 c
  have gy : 0<y := by
    apply Nat.pos_of_ne_zero
    intro l
    rw [l,cero] at g
    omega
  obtain ⟨l,q⟩:=a.2.2 y d gy g
  have v : num y d*den x j≤2^d*3^(peso j x+k)*(iterar j x+1) := by
    unfold num den
    rw [Nat.pow_add]
    calc
      _ = 2^d*3^peso j x*(iterar d y+1) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ t
      _ = _ := by ac_rfl
  have t' : 2^j*3^peso d y*(iterar j x+1)=num x j*den y d := by unfold num den; ac_rfl
  have eq:=Nat.le_antisymm r (Nat.le_of_mul_le_mul_right
      (Nat.le_trans (Nat.le_of_eq t') (Nat.le_trans l v)) (by omega))
  rw [eq,t'] at v
  exact Nat.not_lt_of_le (q (Nat.le_antisymm l v)) (s eq)


theorem peso_unos {k x q : Nat} (a : x+1=2^k*q) : peso k x=k := by
  induction k generalizing x q with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at a
    have b : T x+1=2^k*(3*q) := by
      rw [Nat.mul_left_comm]
      exact vuelta1 x _ a
    rw [peso,ih b]
    omega

theorem cota {k x j : Nat} (p : 0<k) (a : minimo (3^k-1) x j) :
    num x j≤2^k*den x j := by
  have h:=Nat.one_lt_pow (Nat.ne_of_gt p) (by decide : 1<2)
  let y:=2^k-1
  have r : y+1=2^k*1 := by dsimp [y]; omega
  have m:=repetir vuelta1 k y 1 r
  rw [Nat.one_mul,Nat.mul_one] at m
  have s:=(a.2.2 y k (by omega) (by omega)).1
  have z : den y k=3^k := by unfold den; rw [peso_unos r]
  have g : num y k=2^k*3^k := by unfold num; rw [m]
  rw [z,g,Nat.mul_right_comm (2^k)] at s
  exact Nat.le_of_mul_le_mul_right s (Nat.pow_pos (by decide))

theorem largo {k x j : Nat} (p : 0<k) (a : minimo (3^k-1) x j) :
    x<2^k ∧ 2^j<3^peso j x ∧ k≤j := by
  have g:=cota p a
  have b:=Nat.le_trans (piso x j) g
  rw [Nat.mul_comm (den x j)] at b
  have h:=a.2.1
  have t : 2^j*3^k≤2^k*3^peso j x :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by omega : 3^k≤iterar j x+1)) g
  have v := Nat.pow_lt_pow_left (by decide : 2<3) (Nat.ne_of_gt p)
  refine ⟨Nat.le_of_mul_le_mul_right b (positivo _ _),?_,?_⟩
  · rw [Nat.mul_comm (2^k)] at t
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left v (Nat.pow_pos (by decide))) t)
  apply Nat.le_of_not_gt
  intro l
  have s:=Nat.le_trans t (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0<3) (UltimoImpar.tope j x)))
  obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  rw [hm,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,Nat.mul_right_comm (2^j) (2^m)] at s
  exact Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_left s
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
      (Nat.pow_lt_pow_left (by decide) (by omega))

theorem alturas (k : Nat) (p : 0<k) :
    ∃ x j, minimo (3^k-1) x j ∧ x<2^k ∧ 2^j<3^peso j x ∧ k≤j ∧
      ∀ b, libre j (peso j x) b x (iterar j x) := by
  have h : 0<3^k-1 := by
    have := Nat.one_lt_pow (Nat.ne_of_gt p) (by decide : 1<3)
    omega
  obtain ⟨x,j,a⟩:=existe _ h
  obtain ⟨s,t,u⟩:=largo p a
  exact ⟨x,j,a,s,t,u,prohibe h a⟩

#print axioms crece
#print axioms existe
#print axioms origen
#print axioms prohibe
#print axioms alturas
end MinimoCima
