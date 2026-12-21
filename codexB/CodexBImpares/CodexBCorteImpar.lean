import CodexBPrimera

/- Codex B. En el sufijo del visitante se fija el peso, no la longitud.
   La reflexión de F4-257 sólo necesita tantos tritos como impares. -/
namespace CodexBCorteImpar
open Salidas Reinicios PrecioLibre CodexBPrimera
open UltimoImpar (mismo tope imp primera seguir sumarF fijo)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1000000

theorem refleja {n y v : Nat} (r : iterar (n+1) y+1=3^peso (n+1) y*v)
    (e : iterar n y%2=0) :
    ∃ u, primera (n+1) u ∧ (imp (n+1) u).length=peso (n+1) y := by
  have a : y<2^(n+1)*v := by
    have d:=Nat.mul_lt_mul_of_pos_left
      (show iterar (n+1) y<3^peso (n+1) y*v by omega)
      (Nat.pow_pos (n:=n+1) (by decide : 0<2))
    rw [Nat.mul_left_comm] at d
    apply Nat.lt_of_mul_lt_mul_left (a:=3^peso (n+1) y)
    exact Nat.lt_of_le_of_lt (GiroMinimo.piso _ _) d
  let u:=2^(n+1)*v-y
  have h : y+u=2^(n+1)*v := Nat.add_sub_of_le (Nat.le_of_lt a)
  obtain ⟨k,l,c⟩:=mismo _ h
  have t : seguir (n+1) u=1 := by omega
  refine ⟨u,⟨t,?_⟩,k⟩
  intro i hi
  have z:=sumarF i (n-i) u
  rw [Nat.add_sub_of_le (by omega : i≤n)] at z
  have b:=c n (by omega)
  have g:=sumarF n 1 u
  rw [t] at g
  by_contra! r0
  rcases (show seguir i u=0 ∨ seguir i u=1 by omega) with h0|h1
  · have zero : ∀ j,seguir j 0=0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => exact ih
    rw [h0,zero] at z
    rw [z,zero] at g;omega
  rw [h1,fijo] at z
  omega

theorem ultimo {q s d y t : Nat} (g : frontera q s) (hq : 0<q)
    (p : q≤peso (d+1) y) (b : d+1≤peso (d+1) y+s)
    (h : iterar (d+1) y+1=3^q*t) :
    iterar d y%2=1 := by
  obtain ⟨i,l,r,v,_⟩:=CodexBPase.tomar p hq
  have w:=tope l (iterar i y)
  cases l with
  | zero => omega
  | succ n =>
    rw [r,sumar] at h
    rw [r,IntervaloVisita.suma] at b
    have a:=tope i y
    rcases Nat.mod_two_eq_zero_or_one (iterar d y) with u|u
    · rw [show d=i+n by omega,sumar] at u
      obtain ⟨m,c,j⟩:=refleja (v:=t) (y:=iterar i y) (by rw [v];exact h) u
      have := g m (n+1) c (by omega)
      omega
    exact u

theorem suficientes {J V n d p : Nat} (grande : 2^J<3^V) (t : p≤d)
    (e : 2^d*3^(V+n)≤2^(J+n)*3^p) : n<p := by
  have r:=Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0<2) t)) e
  by_contra! a
  have h:=Nat.mul_lt_mul_of_pos_right grande
    (Nat.pow_pos (n:=n) (by decide : 0<3))
  have q:=Nat.pow_le_pow_left (by decide : 2≤3) (n-p)
  have l:=Nat.mul_le_mul_left (2^p*3^p) q
  rw [Nat.mul_right_comm _ _ (2^_),Nat.mul_assoc (2^p) (3^p),
      ←Nat.pow_add,←Nat.pow_add,Nat.add_sub_of_le a] at l
  have b:=Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ l)
    (show 2^J*(2^p*3^n)<2^p*3^(V+n) from by
      rw [Nat.mul_left_comm,Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide)))
  rw [Nat.pow_add 2 J n,Nat.mul_assoc] at r
  exact Nat.not_le_of_gt b r

theorem retrocede {J V n s z t u c x : Nat}
    (grande : 2^(J+2)<3^(V+2)) (g : frontera (n+1) s)
    (p : J+c≤V+s) (pc : 3^u<2^(u+c+1))
    (pz : z%2=1) (h : T z+1=3^(n+1)*t) :
    pase (J+(n+1)+1) (V+(n+1)+1) u x (T z) ↔ pase (J+(n+1)) (V+(n+1)) u x z := by
  constructor
  · rintro ⟨d,y,r,l,b⟩
    have a:=suficientes grande (n:=n) (tope d y)
      (by rw [show J+2+n=J+(n+1)+1 by omega,show V+2+n=V+(n+1)+1 by omega];exact b.1)
    have e:=pares b l pc
    cases d with
    | zero => have f:=tope 0 y;omega
    | succ d =>
      have f:=ultimo (d:=d) (y:=y) (t:=t) g (by omega) (by omega) (by omega)
        (by rw [r]; exact h)
      exact FinDeRacha.regresa pz f r l b
  intro a
  have e:=FinDeRacha.avanza a
  rwa [pz] at e

theorem conserva {n s j v u x z k t : Nat} (g : frontera (n+1) s) (hu : u≤16)
    (p : 2^(j+2)<3^(v+2)) (w : j+9≤v+s) (a : z+1=3^n*(2^k*t)) :
    pase (j+(n+1)+k) (v+(n+1)+k) u x (iterar k z) ↔ pase (j+(n+1)) (v+(n+1)) u x z := by
  induction k generalizing j v z t with
  | zero => rfl
  | succ k ih =>
    rw [@Nat.pow_succ' 2 k,Nat.mul_assoc 2,Nat.mul_left_comm] at a
    have e : z%2=1 := by omega
    have f : T z+1=3^(n+1)*(2^k*t) := by
      rw [Nat.pow_succ',Nat.mul_assoc]
      unfold T
      split <;> omega
    have h:=retrocede (J:=j) (V:=v) (x:=x) p g w (dieciseis hu) e f
    have p' : 2^(j+1+2)<3^(v+1+2) := by
      rw [Nat.pow_succ 2 (j+2),Nat.pow_succ 3 (v+2)]
      omega
    have a' : T z+1=3^n*(2^k*(3*t)) := by
      rw [f,Nat.pow_succ 3 n]
      ac_rfl
    rw [show j+(n+1)+k.succ=j+1+(n+1)+k by omega,show v+(n+1)+k.succ=v+1+(n+1)+k by omega,
        iterar,ih p' (by omega) a']
    rw [show j+1+(n+1)=j+(n+1)+1 by omega,show v+1+(n+1)=v+(n+1)+1 by omega]
    exact h

theorem sinTabla {j v u x z k t : Nat} (hu : u≤16)
    (p : 2^(j+2)<3^(v+2)) (w : j+9≤v+153) (a : z+1=3^262*(2^k*t)) :
    pase (j+263+k) (v+263+k) u x (iterar k z) ↔ pase (j+263) (v+263) u x z :=
  conserva primera263 hu p w a

theorem conTabla {j v u x z k t : Nat} (c : parcial 219 153 85904192) (hu : u≤16)
    (p : 2^(j+2)<3^(v+2)) (w : j+9≤v+153) (a : z+1=3^218*(2^k*t)) :
    pase (j+219+k) (v+219+k) u x (iterar k z) ↔ pase (j+219) (v+219) u x z :=
  conserva (primera219 c) hu p w a

#print axioms refleja
#print axioms ultimo
#print axioms suficientes
#print axioms retrocede
#print axioms conserva
#print axioms sinTabla
#print axioms conTabla
end CodexBCorteImpar
