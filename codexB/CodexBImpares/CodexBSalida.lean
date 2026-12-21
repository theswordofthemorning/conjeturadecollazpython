import CodexBFrente
import CodexBTresPases

/- Codex B. Aplicación simultánea al corte de F4-257 y a la salida
   de F4-268. La separación de las dos paridades en "origen" sigue
   SalidaBandas de Astra con la nueva hipótesis de peso. -/
namespace CodexBSalida
open Salidas Reinicios PrecioLibre BandasLibres CodexBFrente CodexBPrimera
open SalidaBandas (lado toca consume)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

theorem margen {j w n : Nat} (a : 2^j≤3^w) (e : 3≤n) :
    2^(j+n)<3^(w+n-1) := by
  have f : 2^n<3^(n-1) := by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le e
    rw [show 3+k-1=2+k by omega, Nat.pow_add,Nat.pow_add]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (by decide : 2^3<(3:Nat)^2) (Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) k))
  rw [Nat.pow_add,show w+n-1=w+(n-1) by omega,Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ a)
    (Nat.mul_lt_mul_of_pos_left f (Nat.pow_pos (by decide)))

theorem origen {Z a n j w u c s x h V B : Nat}
    (alto : 2^j≤3^w) (digitos : 3^u<2^(u+c+1)) (pares : j+c≤w+s)
    (libro : admisible (n+1) s B) (t0 : 3≤n)
    (z : 3^(n+2)∣Z+1) (p : Z%2=0) (i : T Z%2=a)
    (b : banda h (iterar 2 Z) V)
    (t : pase (j+n+2) (w+n+1+a+h) u x V) :
    h=0 ∧ lado (j+n) (w+n+1) u x Z a := by
  obtain ⟨v,g⟩:=z
  obtain ⟨d,y,l,e,f⟩:=t
  have q : 2<d := by
    apply FinDeRacha.minimo (J:=j+n) (V:=w+n+1+a+h-2)
      (n:=2) (y:=y) (x:=x)
    · exact Nat.lt_of_lt_of_le (margen alto t0)
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.sub_add_cancel (by omega)]
    exact f
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2≤d)
  rw [Nat.add_comm 2 d,sumar] at l
  rw [Nat.add_comm 2 d,IntervaloVisita.suma] at e f
  subst V
  obtain ⟨k,hk,b0,b1,t⟩:=DosBits.errores (DosBits.forma p i g) b
  have u0 : pase (j+n) (w+n+k) u x (iterar d y) := by
    rw [show w+n+1+a+h=w+n+k+peso 2 (iterar d y) by omega] at f
    exact ⟨d,y,rfl,by omega,precio_mas.mp f⟩
  by_cases a0 : iterar d y+1=3^(n+k)*(3*v)
  · obtain ⟨r0,r1⟩:=t a0
    exact ⟨r0,toca g a0 r1 (by omega) (by omega) u0⟩
  obtain ⟨D,hD⟩:=Nat.exists_eq_add_of_le (by omega : 3^(n+k)*(3*v)≤iterar d y)
  rw [hD] at u0
  exact False.elim (impide alto digitos pares libro (by omega) (by omega : D<3^k) u0)

def efecto (J W N u x : Nat) :=
  (∀ z k t, z+1=3^N*(2^k*t) → CodexBTresPases.fijos J W u x z N k) ∧
  ∀ Z a, 3^N∣Z+1 → Z%2=0 → T Z%2=a →
    (libre (J+N+2) (W+N+a) u x (iterar 2 Z) ↔ ¬lado (J+N) (W+N) u x Z a) ∧
    (∀ h V, banda h (iterar 2 Z) V → pase (J+N+2) (W+N+a+h) u x V → h=0)

theorem unir {J W u x n q s B : Nat}
    (h : (J=389 ∧ 246≤W) ∨ (J=390 ∧ 247≤W)) (hu : u≤16)
    (neg : frontera q 153) (pos : admisible s 153 B)
    (hn : 3≤n) (l : q≤n+2) (b : s≤n+1) :
    efecto J W (n+2) u x := by
  constructor
  · intro z k t r
    exact CodexBTresPases.tres (n:=n+1)
      (fun m i a c => Nat.lt_of_lt_of_le (neg m i a c) l) hu h r
  intro Z a z p i
  have d:=SalidaBandas.alcanza h (n:=262) (by decide) hu
  have f : ∀ k V, banda k (iterar 2 Z) V →
      pase (J+(n+2)+2) (W+(n+2)+a+k) u x V →
      k=0 ∧ lado (J+(n+2)) (W+(n+2)) u x Z a := by
    rw [show J+(n+2)=J+2+n by omega,show W+(n+2)=W+1+n+1 by omega]
    intro k V t r
    exact origen d.alto d.digitos d.pares (corre pos b) hn z p i t r
  refine ⟨⟨?_,?_⟩,fun k V t r => (f k V t r).1⟩
  · intro r o
    have c : Z%3=2 := by
      obtain ⟨v,g⟩:=z
      rw [@Nat.pow_succ' 3 (n+1),Nat.mul_assoc] at g
      omega
    exact r 0 _ ⟨1,by decide,by decide,by simp⟩
      (consume (a:=a) (W:=W+(n+2)) (by omega) c p i o)
  intro r k V t e
  exact r (f k V t e).2

theorem doscientasCuarenta {J W u x N : Nat}
    (h : (J=389 ∧ 246≤W) ∨ (J=390 ∧ 247≤W)) (hu : u≤16) (l : 240≤N) :
    efecto J W N u x := by
  obtain ⟨n,e⟩:=Nat.exists_eq_add_of_le (by omega : 2≤N)
  rw [show N=n+2 by omega]
  exact unir h hu CodexBCota240.primera240 tabla239 (by omega) (by omega) (by omega)

theorem doscientasVeinticinco {J W u x N : Nat}
    (a : parcial 219 153 85904192) (b : CodexBPositiva.acota 224 153 4103433)
    (h : (J=389 ∧ 246≤W) ∨ (J=390 ∧ 247≤W)) (hu : u≤16) (l : 225≤N) :
    efecto J W N u x := by
  obtain ⟨n,e⟩:=Nat.exists_eq_add_of_le (by omega : 2≤N)
  rw [show N=n+2 by omega]
  exact unir h hu (primera219 a) (tabla224 b) (by omega) (by omega) (by omega)

#print axioms origen
#print axioms unir
#print axioms doscientasCuarenta
#print axioms doscientasVeinticinco
end CodexBSalida
