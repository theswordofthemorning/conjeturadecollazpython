/- Límite de fecha de las previas. Se termina la cuenta cuando
   sólo quedan inversas R, usando la racha impar restante. -/
import LecturaCorte
namespace PlazoHojas
open Salidas VecinasPrefijo TerminalesHuella InversaHuellas SelectorFinal
open TrasladoBajadas
open Classical
variable {a b x s t n m i j F k u : Nat}

def racha (a : Nat) : Nat :=
  if a%2=0 then 0 else racha (a/2)+1
termination_by a
decreasing_by omega

theorem valor (h : a+1=2^k*u) (p : u%2=1) : racha a=k := by
  induction k generalizing a with
  | zero =>
    simp at h
    rw [racha,if_pos (show a%2=0 by omega)]
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    rw [racha,if_neg (show ¬a%2=0 by omega),ih (a:=a/2) (by omega)]

noncomputable def limite (a : Nat) : Nat :=
  if a≤1 then 0
  else if a%2=0 then limite (a/2)+1
  else if a%4=1 then limite ((3*a+1)/4)+2
  else if Vertical a then limite (a/2)+1
  else racha a
termination_by a
decreasing_by all_goals omega

theorem par (g : 0<a) (h : a%2=0) : limite a=limite (T a)+1 := by
  rw [Salidas.paso (x:=a) (a/2) (by omega),limite,if_neg (show ¬a≤1 by omega),if_pos h]

theorem doble (g : 1<a) (h : a%4=1) : limite a=limite ((3*a+1)/4)+2 := by
  rw [limite,if_neg (by omega),if_neg (show a%2≠0 by omega),if_pos h]

theorem vertical (g : b%2=1) (h : Vertical (2*b+1)) :
    limite (2*b+1)=limite b+1 := by
  rw [limite,if_neg (show ¬2*b+1≤1 by omega),if_neg (show (2*b+1)%2≠0 by omega),
    if_neg (show (2*b+1)%4≠1 by omega),if_pos h,show (2*b+1)/2=b by omega]

theorem tres (h : a%4=3) (q : ¬Vertical a) : limite a=racha a := by
  rw [limite,if_neg (by omega),if_neg (show a%2≠0 by omega),
    if_neg (show a%4≠1 by omega),if_neg q]

theorem parVertical (h : b%4=2) : limite (2*b+1)=limite (T (T b))+3 := by
  have e : T b=b/2 := Salidas.paso _ (by omega)
  have q : T (b/2)=(3*b+2)/4 := Salidas.paso _ (by omega)
  rw [doble (by omega) (by omega : (2*b+1)%4=1),
    par (by omega) (by omega : (3*(2*b+1)+1)/4%2=0),e,q,
    Salidas.paso (x:=(3*(2*b+1)+1)/4) ((3*b+2)/4) (by omega)]

theorem sinVertical (h : a%4=3) (v : ¬Vertical a) : limite a≤limite (T a)+1 := by
  obtain ⟨F,⟨k,u,e,p,o⟩,_⟩ := VecinasPrefijo.existe a
  have r := valor e p
  rw [tres h v,r]
  match k with
  | 0 | 1 => omega
  | 2 =>
    have u1 : 1<T a := by unfold T; split <;> omega
    have w : T a%4=1 := by unfold T; split <;> omega
    rw [doble u1 w]
    omega
  | k+3 =>
    have z : ¬Vertical (T a) := by
      rintro ⟨G,y,l⟩
      have f : FinImpar a F := ⟨_,_,e,p,o⟩
      have eq := unico y (finSiguiente (by omega : a%2=1) f)
      exact v ⟨_,f,by omega⟩
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    have t : T a+1=2^(k+2)*(3*u) := by rw [Nat.mul_left_comm]; unfold T; split <;> omega
    have w : T a%4=3 := by
      rw [Nat.pow_add,Nat.mul_comm (2^k),Nat.mul_assoc] at t
      omega
    rw [tres w z,valor t (by omega)]
    omega

end PlazoHojas
#print axioms PlazoHojas.valor
#print axioms PlazoHojas.sinVertical
