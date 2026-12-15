/- La prueba de disponibilidad a la derecha funciona en cualquier nivel.
   El mismo corte K basta para todas las distancias d. -/
import TablaNivelesPIP
import SalidaUniversal
import ArbolFinito
namespace RamaImpar.PIP
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5500000
attribute [local irreducible] iterar peso T

def D (n H d : Nat) : Prop := Listo n H (peso H n+2+d) (derecho (iterar H n) d)

theorem aumenta (x d : Nat) : derecho x d+1=3^d*(x+1) := by
  have g : 0<3^d*(x+1) := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=d)) (Nat.succ_pos x)
  unfold derecho
  omega

theorem escala (n H d i : Nat) :
    derecho (iterar H (n+9*2^H*i)) d=derecho (iterar H n) d+3^(peso H n+2+d)*i := by
  have a := aumenta (iterar H (n+9*2^H*i)) d
  rw [(alzarNueve _ _ _).1,Nat.add_right_comm (iterar H n) _ 1,Nat.mul_add (3^d),←Nat.mul_assoc,
      ←Nat.pow_add,Nat.add_comm d] at a
  rw [(alzarNueve _ _ _).1]
  have := aumenta (iterar H n) d
  omega

theorem subeD {n H d : Nat} (v : D n H d) (i : Nat) : D (n+9*2^H*i) H d := by
  unfold D
  rw [escala,(alzarNueve _ _ _).2]
  exact subeListo v i

theorem sitioD {x a : Nat} (r : 2^a∣x+1) (d : Nat) :
    2^a∣derecho x d+1 ∧ iterar a (derecho x d)=derecho (iterar a x) d := by
  obtain ⟨q,e⟩ := r
  have g : derecho x d+1=2^a*(3^d*q) := by rw [aumenta,e,Nat.mul_left_comm]
  have u := unos g
  have v := aumenta (iterar a x) d
  rw [unos e,Nat.mul_left_comm] at v
  exact ⟨⟨_,g⟩,by omega⟩

theorem durante {n H a : Nat} (r : 2^a∣iterar H n+1) (d : Nat) :
    D n (H+a) d ↔ Listo n (H+a) (peso H n+2+d+a) (iterar a (derecho (iterar H n) d)) := by
  unfold D
  rw [sumaPesos,Salidas.sumar,pesoUnos r,(sitioD r d).2,
      show peso H n+a+2+d=peso H n+2+d+a by omega]

theorem prolongaD {n H K a d : Nat} (l : a≤K) (r : 2^K∣iterar H n+1)
    (v : D n (H+a) d) : D n (H+K) d := by
  have z := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) r
  rw [durante z] at v
  rw [durante r]
  have f := sigueListo v (K-a)
  have w := sumaPesos a (K-a) (derecho (iterar H n) d)
  rw [Nat.add_sub_of_le l,pesoUnos (sitioD r d).1,pesoUnos (sitioD z d).1] at w
  rw [show peso (K-a) (iterar a (derecho (iterar H n) d))=K-a by omega,←Salidas.sumar,
      Nat.add_assoc H,Nat.add_assoc (peso H n+2+d),Nat.add_sub_of_le l] at f
  exact f

theorem fueraD {n H K k a d t : Nat} (b : 2^(K+1)*3^(H-peso H n)<3^(K+1))
    (r : 2^K∣iterar H (n+9*2^H*k)+1)
    (f : ∀ i, ¬D (n+9*2^H*k+9*2^(H+K)*i) (H+K) d)
    (u : 2^a∣iterar H (n+9*2^H*t)+1) : ¬D (n+9*2^H*t) (H+a) d := by
  intro v
  have w : 2^(K+1)*3^(H-peso H (n+9*2^H*t))<3^(K+1) := by rwa [(alzarNueve _ _ _).2]
  have vt := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left a K)) u
  rw [durante u,cortaListo (H:=H) (p:=peso H (n+9*2^H*t)+2+d)
      (by omega) (by omega) (sitioD u d).1 w,←durante vt] at v
  obtain ⟨z,o,g⟩ := indiceDesde n H K (max k t)
  obtain ⟨i,_,e⟩ := mismaRacha (show k≤z by omega) r g
  have vz := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right a K)) g
  obtain ⟨j,_,eq⟩ := mismaRacha (show t≤z by omega) vt vz
  have h := subeD v j
  rw [←eq] at h
  have l := prolongaD (Nat.min_le_right a K) g h
  rw [e] at l
  exact f i l

#print axioms sitioD
#print axioms prolongaD
#print axioms fueraD
end RamaImpar.PIP
