/- La trayectoria de 80 permite retirar la misma traslación a ambos lados.
   Los parámetros l y k son índices de Bien. Los plazos cuentan pasos de T. -/
import Triangulo
import ConsultasCortas

namespace EntradaOchenta
open Salidas Copa FalloMenor TresUnos

theorem ciclos {a : Nat} (h : a=1 ∨ a=2) (b : Nat) :
    iterar (2*b) a=a ∧ peso (2*b) a=b := by
  have d : T (T a)=a ∧ T a%2+a%2=1 := by rcases h with rfl | rfl <;> decide
  induction b with
  | zero => exact ⟨rfl,rfl⟩
  | succ b ih =>
    rw [show 2*b.succ=2*b+1+1 by omega,abrir,abrir,peso,peso,d.1,ih.1,ih.2]
    omega

theorem ocho (b : Nat) :
    iterar (2+2*b) 8=2 ∧ peso (2+2*b) 8=b := by
  rw [Nat.add_comm 2,show 2*b+2=2*b+1+1 by omega,abrir,abrir,peso,peso]
  exact ciclos (a:=2) (Or.inr rfl) b

theorem ochenta (b : Nat) :
    iterar (7+2*b) 80=2 ∧ peso (7+2*b) 80=b+1 := by
  rw [Nat.add_comm 7]
  have h := ciclos (a:=2) (Or.inr rfl) b
  rw [show 2*b+7=2*b+1+1+1+1+1+1+1 by omega]
  simp only [abrir,peso]
  change iterar (2*b) 2=2 ∧ peso (2*b) 2+0+0+0+1+0+0+0=b+1
  omega

theorem izquierda {b l v : Nat} (p : 243*l+65=2^(2*b+5)*v) :
    iterar (2*b+5) (9*l+2)=1+3^(b+1)*v := by
  rw [show 2*b+5=3+2*(b+1) by omega,Nat.pow_add,Nat.mul_assoc] at p
  have f := Triangulo.racha 3 (9*l+2) ((9*l+3)/8) (by omega)
  have e : iterar 3 (9*l+2)=1+2^(2*(b+1))*v := by omega
  rw [show 2*b+5=3+2*(b+1) by omega,sumar,e,trasladar,
      (ciclos (a:=1) (Or.inl rfl) (b+1)).1,(ciclos (a:=1) (Or.inl rfl) (b+1)).2]

theorem derecha {b l v t : Nat} (u : 2≤b) (p : 243*l+65=2^(2*b+5)*v)
    (z : 3^(2*b-1)*v=1+2^(7+2*b)*t) :
    iterar (4*b+12) (81*l+20)=9*(3^(b+3)*t)+2 := by
  rw [show 2*b+5=2+(2*b+3) by omega,Nat.pow_add,Nat.mul_assoc] at p
  have g : iterar 2 (81*l+20)+1=2^(2*b+3)*v := by
    simp only [iterar]
    rw [paso (x:=81*l+20) ((3*(81*l+20)+1)/2) (by omega)]
    unfold T; split <;> omega
  have s := Triangulo.racha _ _ _ g
  rw [show 2*b+3=4+(2*b-1) by omega, Nat.pow_add 3 4, Nat.mul_assoc, z] at s
  have e : iterar (2+(2*b+3)) (81*l+20)=80+2^(7+2*b)*(81*t) := by
    rw [sumar, Nat.mul_left_comm (2^(7+2*b)), show 2*b+3=4+(2*b-1) by omega]
    omega
  have w := ochenta b
  rw [show 4*b+12=2+(2*b+3)+(7+2*b) by omega,sumar _ (7+2*b),e,trasladar,w.1,w.2,
      show b+3=2+(b+1) by omega, Nat.pow_add 3 2,Nat.mul_assoc, Nat.mul_left_comm (3^(b+1))]
  omega

theorem escala {b v t : Nat} (u : 2≤b) (z : 3^(2*b-1)*v=1+2^(7+2*b)*t) :
    128*(4^b*(3^(b+3)*t))+27*3^b=9*(27^b*v) := by
  have d := congrArg (fun a => 3^(b+3)*a) z
  change 3^(b+3)*(3^(2*b-1)*v)=3^(b+3)*(1+2^(7+2*b)*t) at d
  rw [← Nat.mul_assoc,← Nat.pow_add,show b+3+(2*b-1)=2+3*b by omega,
      Nat.pow_add 3 2,Nat.pow_mul 3 3,Nat.mul_assoc,
      Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (3^(b+3)),Nat.pow_add 2 7,
      Nat.pow_mul 2 2,Nat.mul_assoc] at d
  change 9*(27^b*v)=3^(b+3)+128*(4^b*(3^(b+3)*t)) at d
  rw [d, Nat.pow_add 3 b,Nat.mul_comm (3^b) (3^3)]
  omega

theorem pendiente {b : Nat} (u : 2≤b) : 2*16^b ≤ 27^b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : b+1=2
    · rw [e]; decide
    have := ih (by omega)
    rw [Nat.pow_succ',Nat.pow_succ' (m:=27)]
    omega

theorem menor {b l v t : Nat} (u : 2≤b) (p : 243*l+65=2^(2*b+5)*v)
    (z : 3^(2*b-1)*v=1+2^(7+2*b)*t) : l<3^(b+3)*t := by
  have s := escala u z
  have d := Nat.mul_le_mul_right v (pendiente u)
  rw [Nat.mul_assoc,show 16^b=4^b*4^b by rw [← Nat.pow_add,← Nat.two_mul,Nat.pow_mul],
      Nat.mul_assoc] at d
  have a := Nat.pow_le_pow_left (by decide : 3≤4) b
  have g : 18*(4^b*v)≤128*(3^(b+3)*t)+27 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=b) (by decide : 0<4))
    rw [Nat.mul_add (4^b),Nat.mul_left_comm (4^b) 18,Nat.mul_left_comm (4^b) 128,
        Nat.mul_comm (4^b) 27]
    omega
  rw [Nat.add_comm (2*b) 5,Nat.pow_add,Nat.pow_mul 2 2,Nat.mul_assoc] at p
  change 243*l+65=32*(4^b*v) at p
  omega

theorem holgura {b : Nat} (u : 5≤b) : 4608*12^b+3100*4^b ≤ 81*27^b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : b+1=5
    · rw [e]; decide
    have := ih (by omega)
    rw [Nat.pow_succ',Nat.pow_succ' (m:=4),Nat.pow_succ' (m:=27)]
    omega

theorem corte {b v t : Nat} (u : 5≤b) (z : 3^(2*b-1)*v=1+2^(7+2*b)*t) :
    12*(1+3^(b+1)*v+1)≤9*(3^(b+3)*t)+2 := by
  have hv : 0<v := by cases v with
    | zero => simp at z; omega
    | succ => omega
  have s := escala (by omega) z
  have d := Nat.mul_le_mul_right v (holgura u)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,
      show 12^b=4^b*3^b by rw [← Nat.mul_pow],Nat.mul_assoc (4^b)] at d
  have a := Nat.pow_le_pow_left (by decide : 3≤4) b
  have g := Nat.le_mul_of_pos_right (4^b) hv
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=b) (by decide : 0<4))
  rw [Nat.pow_succ',Nat.mul_assoc 3, Nat.mul_left_comm (4^b) 12,
      Nat.mul_add (4^b),Nat.mul_add (4^b),Nat.mul_one,Nat.mul_left_comm (4^b) 3,
      Nat.mul_add (4^b),Nat.mul_left_comm (4^b) 9,Nat.mul_comm (4^b) 2]
  omega

theorem dos {l v t : Nat} (p : 243*l+65=2^9*v) (z : 3^3*v=1+2^11*t) :
    iterar 20 (9*l+2)=1+243*t := by
  have a := izquierda (b:=2) p
  change iterar 9 (9*l+2)=1+27*v at a
  have d : iterar 9 (9*l+2)=2+2^11*t := by omega
  rw [show 20=9+11 by decide, sumar, d, trasladar]
  rfl

theorem cortoDos {l v t : Nat} (p : 243*l+65=2^9*v) (z : 3^3*v=1+2^11*t)
    (h : (243*t)%2=1) : Bajo (9*(243*t)+2) (9*l+2) := by
  refine ⟨20+1,?_⟩
  rw [sumar, dos p z]
  clear p z
  simp only [iterar]
  unfold T; split <;> omega

theorem cortoTres {l v t : Nat} (p : 243*l+65=2^11*v) (z : 3^5*v=1+2^13*t) :
    Bajo (9*(729*t)+2) (9*l+2) := by
  have a := izquierda (b:=3) p
  change iterar 11 (9*l+2)=1+81*v at a
  have e : iterar 14 (9*l+2)=1+2^6*(16*t) := by
    rw [show 14=11+3 by decide,sumar,a]
    clear a p
    simp only [iterar]
    rw [paso (x:=1+81*v) ((1+81*v)/2) (by omega),
        paso (x:=(1+81*v)/2) ((1+81*v)/4) (by omega),paso (1+2^6*(16*t)) (by omega)]
  clear a p
  refine ⟨14+6,?_⟩
  rw [sumar,e,trasladar]
  clear e
  change 0<1+27*(16*t) ∧ 12*(1+27*(16*t)+1)≤9*(729*t)+2
  omega

theorem cortoCuatro {l v t : Nat} (p : 243*l+65=2^13*v) (z : 3^7*v=1+2^15*t) :
    Bajo (9*(2187*t)+2) (9*l+2) := by
  have a := izquierda (b:=4) p
  change iterar 13 (9*l+2)=1+243*v at a
  refine ⟨13+3,?_⟩
  rw [sumar,a]
  clear a p
  simp only [iterar]
  rw [paso (x:=1+243*v) ((1+243*v)/2) (by omega),
      paso (x:=(1+243*v)/2) ((3*(1+243*v)+2)/4) (by omega),
      paso (x:=(3*(1+243*v)+2)/4) ((3*(1+243*v)+2)/8) (by omega)]
  omega

theorem porCorte {b l v t : Nat} (u : 2≤b) (p : 243*l+65=2^(2*b+5)*v)
    (z : 3^(2*b-1)*v=1+2^(7+2*b)*t) (e : b=2 → (3^(b+3)*t)%2=1)
    (h : Antes (9*(3^(b+3)*t)+2)) : Llega (9*(3^(b+3)*t)+2) := by
  apply ConsultasCortas.raiz h (menor u p z) (derecha u p z)
  rcases (show b=2 ∨ b=3 ∨ b=4 ∨ 5≤b by omega) with rfl | rfl | rfl | hb
  · exact cortoDos p z (e rfl)
  · exact cortoTres p z
  · exact cortoCuatro p z
  · refine ⟨2*b+5,?_⟩
    rw [izquierda p]
    exact ⟨by omega, corte hb z⟩

#print axioms izquierda
#print axioms derecha
#print axioms menor
#print axioms corte
#print axioms dos
#print axioms cortoTres
#print axioms cortoCuatro
#print axioms porCorte

theorem masUno (u : Nat) (r : 0<u) (h : Antes (9*(81*u)+2)) : Llega (81*u+1) := by
  by_cases par : (81*u)%2=1
  · have d : T (81*u+1) = (81*u+1)/2 := paso _ (by omega)
    rw [← un_paso,d]
    exact base completa h _ (by omega) (by omega)
  have j := h (16*u) (by omega)
  have a : iterar 3 (9*(16*u)+2)=54*u+1 := by
    simp only [iterar]
    rw [paso (x:=9*(16*u)+2) (72*u+1) (by omega),
        paso (x:=72*u+1) (108*u+2) (by omega),paso (54*u+1) (by omega)]
  have b : iterar 5 (81*(16*u)+20)=T (81*u+1) := by
    simp only [iterar]
    rw [paso (x:=81*(16*u)+20) (648*u+10) (by omega),
        paso (x:=648*u+10) (324*u+5) (by omega),
        paso (x:=324*u+5) (486*u+8) (by omega),
        paso (x:=486*u+8) (243*u+4) (by omega)]
    rw [paso (x:=243*u+4) ((243*u+4)/2) (by omega),paso (x:=81*u+1) ((243*u+4)/2) (by omega)]
  have f := base completa h (54*u+1) (by omega) (by omega)
  rw [← a,avanza] at f
  rw [← un_paso,← b,avanza]
  exact (mismo_fin j).mp f

theorem raiz {b l v t : Nat} (u : 2≤b) (p : 243*l+65=2^(2*b+5)*v)
    (z : 3^(2*b-1)*v=1+2^(7+2*b)*t)
    (h : Antes (9*(3^(b+3)*t)+2)) : Llega (9*(3^(b+3)*t)+2) := by
  by_cases b2 : b=2
  · subst b
    have d := menor u p z
    have j := h l (by omega)
    have r : Llega (1+243*t) := by
      rw [show 1+243*t=81*(3*t)+1 by omega]
      apply masUno _ (by omega)
      rw [show 81*(3*t)=3^(2+3)*t by omega]
      exact h
    rw [← dos p z,avanza] at r
    rw [← derecha u p z,avanza]
    exact (mismo_fin j).mp r
  · exact porCorte u p z (by omega) h

theorem pasoIndice {b l v t : Nat} (u : 2≤b) (p : 243*l+65=2^(2*b+5)*v)
    (z : 3^(2*b-1)*v=1+2^(7+2*b)*t)
    (h : Antes (9*(3^(b+3)*t)+2)) (f : Bajo (9*(3^(b+3)*t)+2) (81*(3^(b+3)*t)+20)) :
    Bien (3^(b+3)*t) := ConsultasCortas.enlace h (raiz u p z h) f

#print axioms masUno
#print axioms raiz
#print axioms pasoIndice
end EntradaOchenta
