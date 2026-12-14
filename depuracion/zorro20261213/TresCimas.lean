/- Familia de Camaleonas en la que las visitas a plazo fijo dejan un resto.
   Atajo T de Salidas. Todos los encuentros admiten tiempos distintos. -/
import PuenteFases
namespace Cimas
open Salidas PuenteFases

def Reune (n m : Nat) := ∃ i j, iterar i n = iterar j m

theorem quita {x : Nat} (h : x>0) : ∃ s q : Nat, x=2^s*q ∧ q%2=1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · obtain ⟨s,q,eq,hq⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨s+1,q,?_,hq⟩
      rw [Nat.pow_succ',Nat.mul_assoc,←eq]
      omega
    · exact ⟨0,x,by simp,hx⟩

theorem juntas (a b z : Nat) (ha : a+1=z) (hb : b+1=3*z) (hz : z%4=3) :
    iterar 2 a = iterar 2 b := by
  rw [iterar,paso (2*(z/4)+1) (by omega),iterar,paso (3*(z/4)+2) (by omega),
      abrir 1,paso (6*(z/4)+4) (by omega),abrir 0,paso (3*(z/4)+2) (by omega)]

theorem alterna (a b c s q : Nat) (ha : a+1=2^s*q) (hb : b+1=3*(a+1))
    (hc : c+1=3*(b+1)) (hq : q%2=1) :
    iterar (s+2) b=iterar (s+2) a ∨ iterar (s+2) b=iterar (s+2) c := by
  have h1 := repetir vuelta1 s a q ha
  rw [ha,Nat.mul_left_comm] at hb
  rw [hb,Nat.mul_left_comm] at hc
  have h2 := repetir vuelta1 s b (3*q) hb
  have h3 := repetir vuelta1 s c (3*(3*q)) hc
  rw [Nat.one_mul] at h1 h2 h3
  rw [Nat.mul_left_comm] at h2
  rw [Nat.mul_left_comm, Nat.mul_left_comm (3^s)] at h3
  have impar : (3^s*q)%2=1 := by
    rw [Nat.mul_mod, Nat.pow_mod, hq]
    simp
  rw [sumar, sumar s 2 a, sumar s 2 c]
  have dis : (3^s*q)%4=3 ∨ (3*(3^s*q))%4=3 := by omega
  rcases dis with h | h
  · exact Or.inl (juntas _ _ _ h1 h2 h).symm
  · exact Or.inr (juntas _ _ _ h2 h3 h)

theorem tres (t : Nat) :
    ∃ i, iterar i (81*t+41) = iterar i (27*t+13) ∨
         iterar i (81*t+41) = iterar i (243*t+125) := by
  obtain ⟨s,q,h,hq⟩ := quita (show 27*t+14>0 by omega)
  exact ⟨s+2, alterna _ _ _ s q (by omega) (by omega) (by omega) hq⟩

theorem directa (t : Nat) : iterar 7 (1152*t+4) = 243*t+2 := by
  rw [iterar, paso (576*t+2) (by omega),
      iterar, paso (288*t+1) (by omega),
      iterar, paso (432*t+2) (by omega),
      iterar, paso (216*t+1) (by omega),
      iterar, paso (324*t+2) (by omega),
      iterar, paso (162*t+1) (by omega),
      iterar, paso (243*t+2) (by omega), iterar]

theorem alta (t : Nat) : iterar 7 (3456*t+26) = 243*t+2 := by
  rw [iterar, paso (1728*t+13) (by omega),
      iterar, paso (2592*t+20) (by omega),
      iterar, paso (1296*t+10) (by omega),
      iterar, paso (648*t+5) (by omega),
      iterar, paso (972*t+8) (by omega),
      iterar, paso (486*t+4) (by omega),
      iterar, paso (243*t+2) (by omega), iterar]

theorem centro (t : Nat) : iterar 7 (1152*t+580) = 81*t+41 := by
  rw [iterar, paso (576*t+290) (by omega),
      iterar, paso (288*t+145) (by omega),
      iterar, paso (432*t+218) (by omega),
      iterar, paso (216*t+109) (by omega),
      iterar, paso (324*t+164) (by omega),
      iterar, paso (162*t+82) (by omega),
      iterar, paso (81*t+41) (by omega), iterar]

theorem izquierda (t : Nat) : iterar 7 (128*t+58) = 27*t+13 := by
  rw [iterar, paso (64*t+29) (by omega),
      iterar, paso (96*t+44) (by omega),
      iterar, paso (48*t+22) (by omega),
      iterar, paso (24*t+11) (by omega),
      iterar, paso (36*t+17) (by omega),
      iterar, paso (54*t+26) (by omega),
      iterar, paso (27*t+13) (by omega), iterar]

theorem derecha (t : Nat) : iterar 7 (384*t+194) = 243*t+125 := by
  rw [iterar, paso (192*t+97) (by omega),
      iterar, paso (288*t+146) (by omega),
      iterar, paso (144*t+73) (by omega),
      iterar, paso (216*t+110) (by omega),
      iterar, paso (108*t+55) (by omega),
      iterar, paso (162*t+83) (by omega),
      iterar, paso (243*t+125) (by omega), iterar]

theorem subida (i n u : Nat) (h : n+1=2^i*u) :
    iterar i n + 1=3^i*u := by
  simpa only [Nat.one_mul] using repetir vuelta1 i n u h

theorem siete (n u : Nat) (h : n+7=8*u) : iterar 3 n + 7=9*u := by
  exact traslado 3 n 7 u (by decide) h

theorem lleva {i j n m x y : Nat} (h : iterar i n = x) (e : iterar j m = y)
    (r : Nat) (hr : iterar r x=iterar r y) : Reune n m := by
  exact ⟨i+r,j+r,by rw [sumar,sumar j,h,e,hr]⟩

theorem baja (k u : Nat) (hk : k≥3) :
    8*(4^k*u)≤8^k*u := by
  have h : 8≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have m := Nat.mul_le_mul_right (4^k*u) h
  rw [←Nat.mul_assoc (2^k),←Nat.mul_pow] at m
  exact m

theorem salida {k n u : Nat} (hk : k≥3) (hu : 0<u)
    (hn : n+5=8^(k+1)*u) (h : (9^k*u)%64=1) :
    ∃ m, 0<m ∧ 8*m<n ∧ Reune n m := by
  have hy := repetir vuelta5 (k+1) n u hn
  rw [Nat.pow_succ',Nat.mul_assoc] at hn hy
  have hp : 0<4^k*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have hb := baja k u hk
  let t := 9^k*u/128
  rcases (show 9^k*u=128*t+1 ∨ 9^k*u=128*t+65 by unfold t; omega) with he | he
  · have h0 : (8*(4^k*u)-1)+1=2^(2*k+3)*u := by
      rw [Nat.pow_add,Nat.mul_comm _ (2^3),Nat.pow_mul,Nat.mul_assoc]
      change _=8*(4^k*u)
      omega
    have hx := subida _ _ _ h0
    rw [Nat.pow_add,Nat.mul_comm _ (3^3),Nat.pow_mul,Nat.mul_assoc] at hx
    change _ + 1 = 27*(9^k*u) at hx
    have hy' : iterar (3*(k+1)) n=1152*t+4 := by omega
    have hx' : iterar (2*k+3) (8*(4^k*u)-1)=3456*t+26 := by omega
    exact ⟨_,by omega,by omega,lleva hy' hx' 7 ((directa t).trans (alta t).symm)⟩
  · have hy' : iterar (3*(k+1)) n=1152*t+580 := by omega
    have inicio : iterar (3*(k+1)+7) n=81*t+41 := by rw [sumar,hy',centro]
    obtain ⟨r,hr|hr⟩ := tres t
    · have hx := repetir siete k (8^k*u-7) u (by omega)
      have hx' : iterar (3*k) (8^k*u-7)=128*t+58 := by omega
      have fin : iterar (3*k+7) (8^k*u-7)=27*t+13 := by rw [sumar,hx',izquierda]
      exact ⟨_,by omega,by omega,lleva inicio fin r hr⟩
    · have h0 : (2*(4^k*u)-1)+1=2^(2*k+1)*u := by
        rw [Nat.pow_succ',Nat.pow_mul,Nat.mul_assoc]
        change _=2*(4^k*u)
        omega
      have hx := subida _ _ _ h0
      rw [Nat.pow_succ',Nat.pow_mul,Nat.mul_assoc] at hx
      change _ + 1=3*(9^k*u) at hx
      have hx' : iterar (2*k+1) (2*(4^k*u)-1)=384*t+194 := by omega
      have fin : iterar (2*k+1+7) (2*(4^k*u)-1)=243*t+125 := by rw [sumar,hx',derecha]
      exact ⟨_,by omega,by omega,lleva inicio fin r hr⟩

#print axioms quita
#print axioms juntas
#print axioms alterna
#print axioms tres
#print axioms salida
end Cimas
