import SegundaVuelta

/-!
  Tras cualquier número de vueltas del segundo encuentro con −5,
  hay un positivo pequeño que visita a+1. La alternativa de las
  tres cimas permite pasarle el problema de n a la pareja a, a+1.
-/
namespace SegundaVuelta
open Salidas Cimas

variable {n m r k a b u x : ℕ}

def Derecha (a : ℕ) : Prop :=
  ∃ s q : ℕ, a+1=2^s*q ∧ (3^s*q)%4=1

theorem unir (h : Reune n m) (g : Reune m r) : Reune n r := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨p,q,g⟩ := g
  refine ⟨i+p,q+j,?_⟩
  rw [sumar,sumar q,h,←sumar,add_comm j p,sumar,g]

theorem invertir (h : Reune n m) : Reune m n := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨j,i,h.symm⟩

theorem escoge (h : Derecha a) : Reune (3*a+2) (9*a+8) := by
  obtain ⟨s,q,e,hq⟩ := h
  have hu : 3*a+2+1=2^s*(3*q) := by rw [mul_left_comm,←e]; omega
  have hv : 9*a+8+1=2^s*(3*(3*q)) := by rw [mul_left_comm,←hu]; omega
  have hj := subida _ _ _ hu
  have hl := subida _ _ _ hv
  rw [mul_left_comm (3^s) 3] at hj
  rw [mul_left_comm (3^s) 3, mul_left_comm (3^s) 3] at hl
  exact ⟨s+2,s+2,by rw [sumar,sumar s 2 (9*a+8)];exact juntas _ _ _ hj hl (by omega)⟩

theorem dos (h : a%4=2) (d : Derecha (a/4)) : Reune a (a+1) := by
  have h1 : iterar 2 a=3*(a/4)+2 := by
    rw [iterar,paso (2*(a/4)+1) (by omega),iterar,paso (3*(a/4)+2) (by omega),iterar]
  have h2 : iterar 2 (a+1)=9*(a/4)+8 := by
    rw [iterar,paso (6*(a/4)+5) (by omega),iterar,paso (9*(a/4)+8) (by omega),iterar]
  obtain ⟨i,j,hij⟩ := escoge d
  exact ⟨2+i,2+j,by rw [sumar,sumar 2 j (a+1),h1,h2,hij]⟩

theorem escala (hn : n%65536=15775) (hv : Vuelta n k b)
    (he : 9^k*(8*b+2)=8*a+10) :
    8^k*(4*b+1)<2*n ∧ 9^k*(4*b+1)=4*a+5 := by
  have hs := (entrada hn).2
  unfold Vuelta at hv
  rw [pow_succ,mul_assoc,show 8*(8*b+2)=16*(4*b+1) by omega,
      mul_left_comm] at hv
  rw [show 8*b+2=2*(4*b+1) by omega,mul_left_comm] at he
  constructor <;> omega

theorem pequeño (hn : n%65536=15775) (hv : Vuelta n k b)
    (he : 9^k*(8*b+2)=8*a+10) (hk : 1≤k) :
    let m := 4^k*(4*b+1)-1
    0<m ∧ m<n ∧ iterar (2*k+2) m=a+1 := by
  obtain ⟨hl,hr⟩ := escala hn hv he
  have h1 : 2≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have h2 := Nat.mul_le_mul_right (4^k*(4*b+1)) h1
  rw [← mul_assoc (2^k),← mul_pow] at h2
  change _ ≤ 8^k*(4*b+1) at h2
  have h3 : 4≤4^k := Nat.pow_le_pow_right (by decide : 0<4) hk
  have h4 := Nat.mul_le_mul_left (4^k) (show 1≤4*b+1 by omega)
  let m := 4^k*(4*b+1)-1
  have hm : m+1=2^(2*k)*(4*b+1) := by
    rw [pow_mul]
    change m+1=4^k*(4*b+1)
    unfold m
    omega
  have hx := subida _ _ _ hm
  rw [pow_mul] at hx
  change iterar (2*k) m + 1=9^k*(4*b+1) at hx
  have eq : iterar (2*k) m=4*a+4 := by omega
  change 0<m ∧ m<n ∧ iterar (2*k+2) m=a+1
  refine ⟨by omega,by omega,?_⟩
  rw [sumar,eq,iterar,paso (2*a+2) (by omega),iterar,paso (a+1) (by omega),iterar]

theorem extremo (hn : n%65536=15775) (hv : Vuelta n k b)
    (he : 9^k*(8*b+2)=8*a+10) (hk : 4≤k) (ha : a%16=1) :
    ∃ m, 0<m ∧ m<n ∧ Reune a m := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨hl,hr⟩ := escala hn hv he
    have h5 : 8≤8^(k+1) := Nat.pow_le_pow_right (by decide : 0<8)
      (show 1≤k+1 by omega)
    have h6 := Nat.mul_le_mul_left (8^(k+1)) (show 1≤4*b+1 by omega)
    let p := 8^(k+1)*(4*b+1)-5
    have hp : p+5=8^(k+1)*(4*b+1) := by unfold p;omega
    have hg : (9^k*(4*b+1))%64=1 := by rw [pow_succ',mul_assoc] at hr;omega
    obtain ⟨m,hm,hs,hc⟩ := Cimas.salida (by omega) (by omega) hp hg
    have hi := repetir vuelta5 _ _ _ hp
    have h7 : iterar (3*(k+1)) p=4*a := by omega
    have h8 : iterar (3*(k+1)+2) p=a := by
      rw [sumar,h7,iterar,paso (2*a) (by omega),iterar,paso a (by omega),iterar]
    exact ⟨m,hm,by omega,unir ⟨0,3*(k+1)+2,h8.symm⟩ hc⟩

theorem relevo (hn : n%65536=15775) (hv : Vuelta n k b) (hk : 9≤k)
    (he : 9^k*(8*b+2)=8*a+10) (casos : Derecha a ∨ Reune a (a+1) ∨ a%16=1) :
    Socio n := by
  obtain ⟨a',he',_,hx,hy,_,_⟩ := segunda hn hv
  have ha : a'=a := by omega
  subst a'
  have al : Reune n (3*a+2) := ⟨H k,0,hx⟩
  have ar : Reune (9*a+8) (n-1) := ⟨0,H k,hy.symm⟩
  have aux : Reune (3*a+2) (9*a+8) → Socio n := fun h =>
    ⟨n-1,by omega,by omega,unir al (unir h ar)⟩
  rcases casos with h|h
  · exact aux (escoge h)
  obtain ⟨s,q,hq,hi⟩ := quita (show 0<a+1 by omega)
  rcases alterna a (3*a+2) (9*a+8) s q hq (by omega) (by omega) hi with hc|hc
  · have z := unir al (show Reune (3*a+2) a from ⟨_,_,hc⟩)
    rcases h with hu|hu
    · obtain ⟨h1,h2,h3⟩ := pequeño hn hv he (by omega)
      exact ⟨_,h1,h2,unir z (unir hu ⟨0,_,h3.symm⟩)⟩
    · obtain ⟨m,h1,h2,h3⟩ := extremo hn hv he (by omega) hu
      exact ⟨m,h1,h2,unir z h3⟩
  · exact aux ⟨_,_,hc⟩

theorem tresReglas (hn : n%65536=15775) (hv : Vuelta n k b) (hk : 9≤k)
    (he : 9^k*(8*b+2)=8*a+10)
    (casos : Derecha a ∨ a%4=2 ∧ Derecha (a/4) ∨ a%16=1) :
    Socio n := by
  apply relevo hn hv hk he
  exact casos.imp_right (Or.imp_left (fun h => dos h.1 h.2))

#print axioms pequeño
#print axioms extremo
#print axioms relevo
#print axioms tresReglas
end SegundaVuelta
