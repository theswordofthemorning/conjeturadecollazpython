/- Construir una clase de reunión tras fijar arbitrariamente h bits. -/
import DirigirOnce
import FuegoOnce
namespace Dirigir
open Salidas Copa TresUnos SieteRelojes

theorem peso_le (h n : Nat) : peso h n≤h := by
  induction h generalizing n with
  | zero => exact Nat.le_refl 0
  | succ h ih =>
    have := ih (T n)
    rw [peso]
    omega

theorem producto (h n : Nat) :
    3^(peso h n)*n≤2^h*iterar h n ∧ 2^h*iterar h n≤3^(peso h n)*n+3^h := by
  induction h generalizing n with
  | zero => simp [iterar,peso]
  | succ h ih =>
    obtain ⟨h1,h2⟩ := ih (T n)
    have hs := Nat.pow_le_pow_right (by decide : 0<3) (peso_le h (T n))
    have ht : 2*(3^(peso h (T n))*T n)=
        3^(peso h (T n))*(3^(n%2)*n+n%2) := by
      rw [Nat.mul_left_comm]
      have : 2*T n=3^(n%2)*n+n%2 := by
        rcases (show n%2=0 ∨ n%2=1 by omega) with hn|hn <;> simp [T,hn] <;> omega
      rw [this]
    rw [Nat.mul_add,←Nat.mul_assoc (3^(peso h (T n))),←Nat.pow_add] at ht
    rw [iterar,peso,Nat.pow_succ',Nat.mul_assoc 2,Nat.pow_succ']
    have hl := Nat.mul_le_mul_left (3^(peso h (T n))) (show n%2≤1 by omega)
    rw [Nat.mul_one] at hl
    omega

def Intervalo (h n m : Nat) :=
  2^h*n≤m+4^h ∧ m≤2^h*n+136*4^h

theorem intervalo {a u s t : Nat} (ha : a+u=3^s*t) (hu : u≤136) (h : Nat) :
    Intervalo h (iterar h a) (3^(s+peso h a)*t) := by
  obtain ⟨h1,h2⟩ := producto h a
  have hp := Nat.pow_le_pow_left (by decide : 3≤4) h
  have hs := Nat.pow_le_pow_right (by decide : 0<3) (peso_le h a)
  have ht := Nat.mul_le_mul hu (Nat.le_trans hs hp)
  unfold Intervalo
  rw [Nat.add_comm s,Nat.pow_add,Nat.mul_assoc,←ha,Nat.mul_add,Nat.mul_comm _ u]
  omega

theorem intervalo_cerca {h a b m g : Nat} (ha : Intervalo h a m)
    (hb : Intervalo h b (3^g*m)) : Cerca (2^(2*g+h+8)) (3^g) a b := by
  obtain ⟨h1,h2⟩ := ha
  obtain ⟨h3,h4⟩ := hb
  have h5 := Nat.mul_le_mul_left (3^g) h1
  have h6 := Nat.mul_le_mul_left (3^g) h2
  rw [Nat.mul_left_comm, Nat.mul_add] at h5
  rw [Nat.mul_add, Nat.mul_left_comm (3^g) (2^h),Nat.mul_left_comm (3^g) 136] at h6
  have hp := Nat.pow_le_pow_left (by decide : 3≤4) g
  have hh : 2^h≤4^h := Nat.pow_le_pow_left (by decide) h
  have he : 2^h*2^(2*g+h+8)=256*(4^g*4^h) := by
    rw [←Nat.pow_add,show h+(2*g+h+8)=8+(2*g+2*h) by omega,Nat.pow_add,
        Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
  have ht := Nat.mul_le_mul_right (4^h) hp
  have hu := Nat.le_mul_of_pos_left (4^h) (Nat.pow_pos (by decide : 0<3) (n:=g))
  have hv := Nat.mul_le_mul_left (3^g) hh
  rw [Nat.mul_comm (3^g) (2^h)] at hv
  unfold Cerca
  constructor <;> apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos h) <;>
    rw [Nat.mul_add,Nat.mul_add,he] <;> omega

def Extension (L h a b c d : Nat) :=
  ∃ l w, l≤L ∧ w<2^l ∧ ∀ v,
    iterar (h+l) (a+2^h*(c*(w+2^l*v)))=
    iterar (h+l) (b+2^h*(d*(w+2^l*v)))

theorem invertir {L h a b c d : Nat} (he : Extension L h a b c d) :
    Extension L h b a d c := by
  obtain ⟨l,w,hl,hw,ht⟩ := he
  exact ⟨l,w,hl,hw,fun v => (ht v).symm⟩

theorem ordenar {h a b u v s p t G C : Nat}
    (ha : a+u=3^s*t) (hu : u≤136) (hb : b+v=3^p*t) (hv : v≤136)
    (hc : C%2=1) (hs : s+peso h a≤p+peso h b)
    (hg : p+peso h b≤s+peso h a+G) :
    Extension (16*G+6*h+52) h a b (3^s*C) (3^p*C) := by
  let g := p+peso h b-(s+peso h a)
  have hj : p+peso h b=g+(s+peso h a) := by unfold g; omega
  have h1 := intervalo ha hu h
  have h2 := intervalo hb hv h
  rw [hj,Nat.pow_add 3 g,Nat.mul_assoc] at h2
  have ht := intervalo_cerca h1 h2
  have ho : (3^(s+peso h a)*C)%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod,hc]; simp
  obtain ⟨l,w,hl,hw,he⟩ := dirigir _ _ _ _ _ ho ht
  refine ⟨l,w,by unfold g at *; omega,hw,?_⟩
  intro z
  rw [sumar,sumar h l (b+_),trasladar,trasladar,
      ←Nat.mul_assoc (3^(peso h a)),←Nat.mul_assoc (3^(peso h a)),
      ←Nat.mul_assoc (3^(peso h b)),←Nat.mul_assoc (3^(peso h b)),
      ←Nat.pow_add,←Nat.pow_add,Nat.add_comm (peso h a),Nat.add_comm (peso h b),
      hj,Nat.pow_add 3 g,Nat.mul_assoc (3^g)]
  exact he z

theorem prolongar {a b u v s p t G C : Nat}
    (ha : a+u=3^s*t) (hu : u≤136) (hb : b+v=3^p*t) (hv : v≤136)
    (hc : C%2=1) (hs : s≤p+G) (hp : p≤s+G) (h : Nat) :
    Extension (16*G+22*h+52) h a b (3^s*C) (3^p*C) := by
  rw [show 16*G+22*h+52=16*(G+h)+6*h+52 by omega]
  have hl := peso_le h a
  have hr := peso_le h b
  by_cases ht : s+peso h a≤p+peso h b
  · exact ordenar ha hu hb hv hc ht (by omega)
  · exact invertir (ordenar hb hv ha hu hc (by omega) (by omega))

#print axioms producto
#print axioms intervalo_cerca
#print axioms prolongar
end Dirigir
