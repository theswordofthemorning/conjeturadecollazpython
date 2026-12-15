/- El origen determina la palabra, los niveles y la respuesta en el plazo elegido. -/
import DosLadosPIP
namespace RamaImpar.PIP
open Salidas Reinicios AlturaVecinas Universal
set_option maxHeartbeats 5100000
attribute [local irreducible] iterar peso T

def Reune (b a q x h L : Nat) : Prop :=
  let y := 3^L*q-1
  a≤L+(h-peso h x) ∧ L≤a+8 ∧
  (L<a ∨ (a<L ∧ L=a+(invitado b).1)) ∧
  iterar h y=iterar h x ∧ L+peso h y=a+peso h x

theorem disponibles {b k t a q L : Nat} (f : ladoSolo (b,k)=true) (c : niveles (b,k)=true)
    (r : iterar 20 (b+9*2^20*t)+1=2^a*q) (l : L≤a+8) :
    Listo (b+9*2^20*t) (20+a) (15+L) (3^L*q-1) ↔
    L<a ∨ (a<L ∧ L=a+(invitado b).1) := by
  obtain ⟨_,w,u,_,v⟩ := datos f t
  by_cases d : L<a
  · exact iff_of_true (izquierda r u v d) (Or.inl d)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤L)
  have g : 2^a∣iterar 20 (b+9*2^20*t)+1 := ⟨_,r⟩
  have x := cualesD (d:=j) f c g (by omega)
  have y := unos r
  rw [←Salidas.sumar] at y
  unfold D derecho at x
  rw [y,←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm j a,sumaPesos,w,pesoUnos g,
      show 13+a+2+j=15+(a+j) by omega] at x
  rw [x]
  omega

theorem criterioPIP {b k t a q x h : Nat} (f : ladoSolo (b,k)=true) (c : niveles (b,k)=true)
    (r : iterar 20 (b+9*2^20*t)+1=2^a*q) (y : x+1=3^a*q)
    (l : Umbral 7 (h-peso h x-1) a) :
    Directa (b+9*2^20*t) (20+a+h) ↔ ∃ L, Reune b a q x h L := by
  obtain ⟨p,w,_⟩ := datos f t
  rw [Universal.criterio p r y (by rw [w]; exact l)]
  apply exists_congr
  intro L
  unfold Nivel Reune
  dsimp only
  rw [w,show 20-13=7 by decide,show a+7+1=a+8 by omega,show 13+2=15 by decide]
  by_cases d : L≤a+8
  · rw [disponibles f c r d]
  · simp [d]

theorem umbralMayor {B E e a s : Nat} (l : E≤e) (g : e<s) (v : s≤a)
    (c : 2^(s-e)*3^(B+1+e)<3^(s-e)) : Umbral B E a := by
  have q : 2^(a-E)*3^(B+1+e)<3^(a-E) := by
    have t := escalaRacha (B:=B+1+e) (K:=s-e-1) (by rw [show s-e-1+1=s-e by omega]; exact c)
    exact t _ (by omega)
  have m := Nat.pow_le_pow_right (n:=3) (by decide) (show B+1+E≤B+1+e by omega)
  have n := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ m) q
  have d := Nat.mul_lt_mul_of_pos_right n (Nat.pow_pos (by decide) : 0<3^E)
  rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,Nat.sub_add_cancel (by omega : E≤a),
      show B+1+E+E=B+1+2*E by omega] at d
  exact ⟨by omega,d⟩

theorem veintiuno {b k t a q x : Nat} (f : ladoSolo (b,k)=true) (c : niveles (b,k)=true)
    (r : iterar 20 (b+9*2^20*t)+1=2^a*q) (y : x+1=3^a*q)
    (l : 93≤a) (pi : x%4=2) :
    Directa (b+9*2^20*t) (20+a+21) ↔ ∃ L, Reune b a q x 21 L := by
  have w : 1≤peso 21 x := by
    rw [peso,peso,T,if_pos (by omega)]
    omega
  exact criterioPIP f c r y (umbralMayor (e:=19) (by omega) (by decide) l (by decide))

#print axioms criterioPIP
#print axioms umbralMayor
#print axioms veintiuno
end RamaImpar.PIP
