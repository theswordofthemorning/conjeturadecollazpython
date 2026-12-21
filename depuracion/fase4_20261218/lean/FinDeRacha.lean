import PrecioLibre
import UnSigno

/- Desde cierto punto de una racha de impares, el pase sólo
   se transmite. No se puede ganar por la preimagen par. -/
namespace FinDeRacha
open Salidas Reinicios PrecioLibre UnSigno
set_option exponentiation.threshold 2048

theorem minimo {J V n d y x : Nat}
    (grande : 2^J<3^V) (e : precio (J+n) (V+n) d (peso d y) x y) :
    n<d := by
  apply Nat.lt_of_not_ge
  intro a
  have g:=e.1
  have r:=Nat.le_trans g (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0<3) (UltimoImpar.tope d y)))
  have h:=Nat.mul_lt_mul_of_pos_right grande
    (Nat.pow_pos (n:=n) (by decide : 0<3))
  have q:=Nat.pow_le_pow_left (by decide : 2≤3) (n-d)
  have t : 2^n*3^d≤2^d*3^n := by
    have l:=Nat.mul_le_mul_left (2^d*3^d) q
    rw [Nat.mul_right_comm _ _ (2^_), Nat.mul_assoc (2^d) (3^d),
        ←Nat.pow_add,←Nat.pow_add,Nat.add_sub_of_le a] at l
    exact l
  have b:=Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ t)
    (show 2^J*(2^d*3^n)<2^d*3^(V+n) from by
      rw [Nat.mul_left_comm,Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide)))
  rw [Nat.pow_add 2 J n, Nat.mul_assoc] at r
  exact Nat.not_le_of_gt b r

theorem ultimo {d q s y t : Nat} (l : q+s≤d) (a : 0<q+s)
    (g : UltimoImpar.supera q s) (b : d≤peso d y+s)
    (h : iterar d y+1=3^(q+s)*t) : iterar (d-1) y%2=1 := by
  let i:=d-(q+s)
  let n:=q+s-1
  have en : q+s=n+1 := by unfold n; omega
  have ed : d=i+(n+1) := by unfold i; omega
  have e : d-1=i+n := by omega
  have w:=UltimoImpar.tope i y
  rw [ed,IntervaloVisita.suma] at b
  rw [ed,sumar,en] at h
  rw [e,sumar]
  rcases Nat.mod_two_eq_zero_or_one (iterar n (iterar i y)) with f|f
  · have z:=UltimoImpar.ultimo_par g (by omega : n+1≤peso (n+1) (iterar i y)+s) h f
    omega
  exact f

theorem avanza {j v u x z : Nat} (a : pase j v u x z) :
    pase (j+1) (v+z%2) u x (T z) := by
  simpa [peso,iterar] using sigue a 1

theorem regresa {j v u x z d y : Nat} (pz : z%2=1) (py : iterar d y%2=1)
    (r : iterar (d+1) y=T z) (l : peso (d+1) y≤v+1+u)
    (b : precio (j+1) (v+1) (d+1) (peso (d+1) y) x y) : pase j v u x z := by
  have h : iterar d y=z := by
    rw [sumar] at r
    change T (iterar d y)=T z at r
    unfold T at r
    split at r <;> split at r <;> omega
  have e : peso (d+1) y=peso d y+1 := by
    rw [IntervaloVisita.suma]
    simp [peso,py]
  rw [e] at l b
  exact ⟨d,y,h,by omega,precio_mas.mp b⟩

theorem final_impar {J V n q s z t u c x : Nat}
    (grande : 2^(J+1)<3^(V+1)) (g : UltimoImpar.supera q s) (w : q+s=n+1)
    (p : J+c≤V+s) (pc : 3^u<2^(u+c+1))
    (pz : z%2=1) (h : T z+1=3^(q+s)*t) :
    pase (J+n+1) (V+n+1) u x (T z) ↔ pase (J+n) (V+n) u x z := by
  constructor
  · rintro ⟨d,y,r,l,b⟩
    have a:=minimo grande (n:=n) (d:=d) (y:=y) (x:=x)
      (by rw [show J+1+n=J+n+1 by omega,show V+1+n=V+n+1 by omega]; exact b)
    have e:=pares b l pc
    have f:=ultimo (q:=q) (s:=s) (d:=d) (y:=y) (by omega) (by omega) g
      (by omega) (by rw [r]; exact h)
    cases d with
    | zero => omega
    | succ d => exact regresa pz f r l b
  intro a
  have e:=avanza a
  rwa [pz] at e

#print axioms ultimo
#print axioms final_impar

theorem conserva {j v u x z k t : Nat} (hu : u≤16)
    (p : 2^(j+2)<3^(v+2)) (w : j+9≤v+153) (a : z+1=3^415*(2^k*t)) :
    pase (j+416+k) (v+416+k) u x (iterar k z) ↔ pase (j+416) (v+416) u x z := by
  induction k generalizing j v z t with
  | zero => rfl
  | succ k ih =>
    rw [@Nat.pow_succ' 2 k,Nat.mul_assoc 2,Nat.mul_left_comm] at a
    have e : z%2=1 := by omega
    have f : T z+1=3^416*(2^k*t) := by
      rw [show 416=415+1 by decide,Nat.pow_succ',Nat.mul_assoc]
      unfold T
      split <;> omega
    have h:=final_impar (J:=j+1) (V:=v+1) p UltimoImpar.numero.1
      (n:=415) (x:=x) (by decide) (by omega) (dieciseis hu) e f
    have p' : 2^(j+1+2)<3^(v+1+2) := by
      rw [Nat.pow_succ 2 (j+2),Nat.pow_succ 3 (v+2)]
      omega
    have a' : T z+1=3^415*(2^k*(3*t)) := by
      rw [f,show 416=415+1 by decide, Nat.pow_succ]
      ac_rfl
    rw [show j+416+k.succ=j+1+416+k by omega,show v+416+k.succ=v+1+416+k by omega,
        iterar,ih p' (by omega) a']
    rw [show j+1+415+1=j+1+416 by omega,show v+1+415+1=v+1+416 by omega,
        show j+1+415=j+416 by omega, show v+1+415=v+416 by omega] at h
    exact h

theorem niveles {j v : Nat} (h : (j=389 ∧ 245≤v) ∨ (j=390 ∧ 246≤v)) :
    2^(j+2)<3^(v+2) ∧ j+9≤v+153 := by
  refine ⟨?_,by omega⟩
  rcases h with ⟨rfl,a⟩|⟨rfl,a⟩
  · exact Nat.lt_of_lt_of_le (by decide +kernel : 2^(389+2)<(3:Nat)^(245+2))
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.lt_of_lt_of_le (by decide +kernel : 2^(390+2)<(3:Nat)^(246+2))
    (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms conserva
#print axioms niveles

def cierre (j w u x z : Nat) : Prop :=
  pase j w u x z ∨ (pase j (w-1) u x (izquierda z) ∧ pase j (w+1) u x (derecha z))

theorem persiste {j w u x z : Nat} (h : cierre j w u x z)
    (v : 0<w) (r : z%3≠0) : cierre (j+1) (w+z%2) u x (T z) := by
  rcases h with a|⟨b,c⟩
  · exact Or.inl (avanza a)
  have l:=avanza b
  have d:=avanza c
  by_cases h : z%3=2
  · obtain ⟨a,e,p,q,_⟩:=desde_dos z h
    rw [a,p,show w-1+z%2=w+z%2-1 by omega] at l
    rw [e,q,show w+1+z%2=w+z%2+1 by omega] at d
    exact Or.inr ⟨l,d⟩
  left
  have t:=desde_uno z (by omega)
  rcases Nat.mod_two_eq_zero_or_one z with e|e
  · simp only [auxiliar,e,ite_true] at t
    rw [t,show w-1+izquierda z%2=w+z%2 by unfold izquierda; omega] at l
    exact l
  simp only [auxiliar,e,Nat.one_ne_zero,ite_false] at t
  rw [t,show w+1+derecha z%2=w+z%2 by unfold derecha; omega] at d
  exact d

theorem familia {j w u x z : Nat} (v : 0<w) (q : Nat) :
    cierre j w u (x+2^j*(3^u*q)) (z+3^(w+u)*q) ↔ cierre j w u x z := by
  let a:=3^(w-1+u)*q
  have h : 3^(w+u)*q=3*a := by
    unfold a
    rw [show w+u=w-1+u+1 by omega,@Nat.pow_succ' 3 (w-1+u),Nat.mul_assoc]
  have l : izquierda (z+3^(w+u)*q)=izquierda z+a := by
    unfold izquierda
    rw [h]
    omega
  have d : derecha (z+3^(w+u)*q)=derecha z+3^(w+1+u)*q := by
    unfold derecha
    rw [show w+1+u=w+u+1 by omega,@Nat.pow_succ' 3 (w+u),Nat.mul_assoc,h]
    omega
  unfold cierre
  rw [l,d]
  unfold a
  rw [PrecioLibre.clase, PrecioLibre.clase, PrecioLibre.clase]

#print axioms persiste
#print axioms familia
end FinDeRacha
