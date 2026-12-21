import UnSigno
import GiroMinimo

/- La pérdida aditiva sólo se carga en los pasos impares. Se admite
   k hasta trece, un impar suplementario y preguntas hasta 392. -/
namespace PrecioSigno
open Salidas Reinicios UnSigno
def B : Nat := 196608

theorem sitio {x : Nat} (p : 0<x) (j : Nat) : 0<iterar j x := by
  induction j generalizing x with
  | zero => exact p
  | succ j ih =>
    rw [iterar]
    apply ih
    unfold T
    split <;> omega

theorem menor {x : Nat} (hx : 65536≤x) (f : ¬socio x) (j : Nat) :
    x ≤ iterar j x := by
  by_cases r : iterar j x<x
  · exact False.elim (f ⟨_,sitio (by omega) j,r,j,0,rfl⟩)
  omega

theorem subir (x : Nat) (h : 65536≤x) :
    2*B^(x%2)*T x ≤ 3^(x%2)*(B+1)^(x%2)*x := by
  rcases Nat.mod_two_eq_zero_or_one x with e|e <;> simp [T,e,B] <;> omega

theorem arriba (j x : Nat) (h : ∀ i<j, 65536≤iterar i x) :
    2^j*B^peso j x*iterar j x ≤ 3^peso j x*(B+1)^peso j x*x := by
  induction j generalizing x with
  | zero => simp [iterar,peso]
  | succ j ih =>
    have f:=subir x (h 0 (by omega))
    have g:=ih (T x) (fun i p => h (i+1) (by omega))
    rw [iterar,peso,Nat.pow_succ',Nat.pow_add,Nat.pow_add,Nat.pow_add]
    refine Nat.le_trans (m:=2*B^(x%2)*(3^peso j (T x)*(B+1)^peso j (T x)*T x)) ?_ ?_
    · exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ g)
    · have r:=Nat.mul_le_mul_left (3^peso j (T x)*(B+1)^peso j (T x)) f
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans r (Nat.le_of_eq (by ac_rfl)))

set_option exponentiation.threshold 2048
set_option maxRecDepth 6000
theorem margen (n : Nat) (h : n≤264) : 500*(B+1)^n < 501*B^n := by
  let m:=264-n
  have a : 500*(B+1)^264 < 501*B^264 := by decide +kernel
  rw [show 264=n+m by unfold m; omega,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc] at a
  exact Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right B 1) m)) a)

theorem mayor {j l x y e g a : Nat} (hx : 65536≤x) (f : ¬socio x)
    (hw : peso j x ≤ 262)
    (v : 3^a*2^e*iterar l y*B^2 ≤ 3^g*iterar j x*(B+1)^2)
    (imposible : 501*(3^(peso j x+g)*2^l)<500*(3^(peso l y+a)*2^(j+e))) :
    y < x := by
  have hi:=arriba j x (fun i _ => Nat.le_trans hx (menor hx f i))
  by_cases h : y<x
  · exact h
  have inf:=Nat.le_trans (Nat.mul_le_mul_left (3^peso l y) (Nat.le_of_not_gt h)) (GiroMinimo.piso l y)
  have c : 3^(peso l y+a) * 2^(j+e) * (B^(peso j x+2)*x) ≤
      3^(peso j x+g)*2^l * ((B+1)^(peso j x+2)*x) := by
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_add]
    have ia:=Nat.mul_le_mul_right (3^a*2^j*2^e*(B^peso j x*B^2)) inf
    have b:=Nat.mul_le_mul_right (2^l*2^j*B^peso j x) v
    have d:=Nat.mul_le_mul_right (2^l*3^g*(B+1)^2) hi
    refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ia ?_)
    refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans b ?_)
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans d (Nat.le_of_eq (by ac_rfl)))
  have a:=Nat.mul_lt_mul_of_pos_right imposible
    (show 0<B^(peso j x+2)*x from Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
  have b:=Nat.mul_le_mul_left 500 c
  rw [Nat.mul_assoc 500] at a
  have d:=Nat.lt_of_lt_of_le a b
  have r:=Nat.mul_le_mul_left (3^(peso j x+g)*2^l)
    (Nat.mul_le_mul_right x (Nat.le_of_lt (margen (peso j x+2) (by omega))))
  exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans r (Nat.le_of_eq (by ac_rfl)))) d)


def supera (j l w p : Nat) : Prop := 7863*w+4961*l < 7863*p+4961*j

set_option maxHeartbeats 0 in
theorem huecos (d : Nat) (h : 0<d) (b : d≤393) :
    501*3^(4961*d/7863)<500*2^d ∧ 501*2^d<500*3^(4961*d/7863+1) := by
  have t : ∀ i<393, 501*3^(4961*(i+1)/7863)<500*2^(i+1) ∧
      501*2^(i+1)<500*3^(4961*(i+1)/7863+1) := by decide +kernel
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  exact t i (by omega)

theorem separar {j l w p : Nat} (hj : j≤393) (hl : l≤393)
    (s : supera j l w p) : 501*(3^w*2^l)<500*(3^p*2^j) := by
  unfold supera at s
  by_cases u : l<j
  · have a:= (huecos (j-l) (by omega) (by omega)).1
    have b:=(Nat.pow_le_pow_right (by decide : 0<3)
      (by omega : w≤p+4961*(j-l)/7863))
    rw [Nat.pow_add] at b
    have h:=Nat.mul_lt_mul_of_pos_right a
      (show 0<3^p*2^l from Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    have d:=Nat.mul_le_mul_left 501 (Nat.mul_le_mul_right (2^l) b)
    have e : (2:Nat)^j=2^(j-l)*2^l := by rw [←Nat.pow_add,Nat.sub_add_cancel (by omega)]
    rw [e]
    exact Nat.lt_of_le_of_lt d (Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_lt_of_le h (Nat.le_of_eq (by ac_rfl))))
  have a : 501*2^(l-j)<500*3^(4961*(l-j)/7863+1) := by
    by_cases r : l=j
    · rw [r,Nat.sub_self]; decide
    exact (huecos _ (by omega) (by omega)).2
  have b:=(Nat.pow_le_pow_right (by decide : 0<3)
    (by omega : w+(4961*(l-j)/7863+1)≤p))
  rw [Nat.pow_add] at b
  have h:=Nat.mul_lt_mul_of_pos_right a
    (show 0<3^w*2^j from Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have d:=Nat.mul_le_mul_left 500 (Nat.mul_le_mul_right (2^j) b)
  have e : (2:Nat)^l=2^(l-j)*2^j := by rw [←Nat.pow_add,Nat.sub_add_cancel (by omega)]
  rw [e]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_lt_of_le h (Nat.le_of_eq (by ac_rfl)))) d

theorem retirar {j l x y e g a : Nat} (hx : 65536≤x) (hy : 0<y)
    (hj : j≤392) (hl : l≤393) (he : e≤1)
    (hp : peso l y+a≤14 ∨ peso j x≤262)
    (v : 3^a*2^e*iterar l y*B^2 ≤ 3^g*iterar j x*(B+1)^2)
    (p : supera (j+e) l (peso j x+g) (peso l y+a))
    (union : ∃ i d, iterar i x=iterar d y) : socio x := by
  apply Classical.byContradiction
  intro f
  have w : peso j x≤262 := by unfold supera at p; omega
  exact f ⟨y,hy,mayor hx f w v (separar (by omega) (by omega) p),union⟩

#print axioms huecos
#print axioms separar
#print axioms retirar

variable {j l x y i : Nat}

theorem directa (hx : 65536≤x) (hy : 0<y) (hj : j≤392) (hl : l≤393)
    (h : iterar l y=iterar j x)
    (hp : peso l y≤14 ∨ peso j x≤262)
    (e : supera j l (peso j x) (peso l y)) : socio x := by
  apply retirar (j:=j) (e:=0) (a:=0) (g:=0) hx hy hj hl (by decide) hp _ e ⟨j,l,h.symm⟩
  rw [h]
  simp [B]
  omega

theorem antes (hx : 65536≤x) (hy : 0<y) (hj : j≤392) (hl : l≤393)
    (h : iterar l y=izquierda (iterar j x))
    (hp : peso j x≤262)
    (s : signo (iterar j x) i 0)
    (e : supera j l (peso j x) (peso l y+1)) : socio x := by
  apply retirar (j:=j) (e:=0) (a:=1) (g:=0) hx hy hj hl (by decide)
    (Or.inr hp) _ e
  · exact ⟨j+(i+1),l+(i+1),by rw [sumar,sumar l (i+1),h]; exact (coincide s).symm⟩
  rw [h]
  simp [B,izquierda]
  omega

theorem por_tres (hx : 65536≤x) (hy : 0<y) (hj : j≤392) (hl : l≤393)
    (h : iterar l y≤3*iterar j x+2)
    (hp : peso l y≤14 ∨ peso j x≤262)
    (e : supera j l (peso j x+1) (peso l y))
    (union : ∃ a b, iterar a x=iterar b y) : socio x := by
  by_cases f : socio x
  · exact f
  have := menor hx f j
  apply retirar (j:=j) (e:=0) (a:=0) (g:=1) hx hy hj hl (by decide) hp _ e union
  simp [B]
  omega

theorem despues (hx : 65536≤x) (hy : 0<y) (hj : j≤392) (hl : l≤393)
    (h : iterar l y=derecha (iterar j x))
    (hp : peso j x≤262)
    (s : signo (iterar j x) i 1)
    (e : supera j l (peso j x+1) (peso l y)) : socio x := by
  apply por_tres hx hy hj hl _ (Or.inr hp) e
  · exact ⟨j+(i+1),l+(i+1),by rw [sumar,sumar l (i+1),h]; exact (coincide s).symm⟩
  rw [h,derecha]
  omega

theorem impar (hx : 65536≤x) (hy : 0<y) (hj : j≤392) (hl : l≤393)
    (hm : iterar j x%2=1) (h : iterar l y=3*iterar j x+1)
    (hp : peso l y≤14)
    (e : supera j l (peso j x+1) (peso l y)) : socio x := by
  apply por_tres hx hy hj hl (by omega) (Or.inl hp) e
  exact ⟨j+1,l+1,by rw [sumar,sumar l 1,h]; exact (uno_siguiente hm).2.1.symm⟩

theorem salida_cero (hx : 65536≤x) (hy : 0<y) (hj : j≤392) (hl : l≤393)
    (hm : iterar j x%2=1) (h : iterar l y=(iterar j x-1)/2)
    (hp : peso l y≤14)
    (s : signo (T (iterar j x)) i 0)
    (e : supera (j+1) l (peso j x) (peso l y)) : socio x := by
  apply retirar (j:=j) (e:=1) (a:=0) (g:=0) hx hy hj hl (by decide)
    (Or.inl hp) _ e
  · refine ⟨(j+1)+(i+1),l+(i+1),?_⟩
    rw [sumar (j+1),sumar j 1,sumar l (i+1),h,←(uno_siguiente hm).2.2.1]
    exact (coincide s).symm
  rw [h]
  simp [B]
  omega

theorem salida_uno (hx : 65536≤x) (hy : 0<y) (hj : j≤392) (hl : l≤393)
    (hm : iterar j x%2=1) (h : iterar l y=3*iterar j x+2)
    (hp : peso l y≤14)
    (s : signo (T (iterar j x)) i 1)
    (e : supera j l (peso j x+1) (peso l y)) : socio x := by
  apply por_tres hx hy hj hl (by omega) (Or.inl hp) e
  refine ⟨(j+1)+(i+1),(l+1)+(i+1),?_⟩
  rw [sumar (j+1),sumar j 1,sumar (l+1) (i+1),sumar l 1,h]
  have a:=(coincide s).symm
  change _ = iterar _ (derecha (T _)) at a
  rw [(uno_siguiente hm).2.2.2] at a
  exact a

#print axioms directa
#print axioms antes
#print axioms despues
#print axioms impar
#print axioms salida_cero
#print axioms salida_uno
end PrecioSigno
