/- El término k=a+1 a la izquierda corresponde a quitar el factor 3 de q.
   Si z es 1, el visitante sería cero y debe descartarse. -/
import DosLadosPIP
namespace RamaImpar.PIP
open Salidas Reinicios AlturaVecinas
attribute [local irreducible] iterar peso T

theorem borde {n a z : Nat} (r : iterar 20 n+1=2^a*(3*z))
    (b : 9*(iterar 20 n+1)≤16*n) (l : 1<z) :
    Listo n (20+a) 14 (z-1) := by
  have h := Nat.le_mul_of_pos_left (3*z) (Nat.two_pow_pos a)
  have u : 2^20≤2^(20+a) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨z-1,0,by omega,by omega,by rw [iterar],?_,?_⟩
  · rw [peso]; decide
  · rw [peso]; omega

theorem bordeF {n a z h x : Nat} (r : iterar 20 n+1=2^a*(3*z))
    (b : 9*(iterar 20 n+1)≤16*n) (p : 0<n) (w : peso 20 n=13)
    (y : x+1=3^a*(3*z)) (l : 1<z) (c : iterar h (z-1)=iterar h x)
    (d : peso h (z-1)=a+1+peso h x) : Directa n (20+a+h) := by
  have f := unos r
  rw [←Salidas.sumar] at f
  have g := sigueListo (borde r b l) h
  rw [c,d] at g
  rw [directaListo p,Salidas.sumar (a:=20+a),sumaPesos (20+a) h,sumaPesos 20 a,
      w,pesoUnos (show 2^a∣_ from ⟨_,r⟩),show iterar (20+a) n=x by omega]
  rw [show 13+a+peso h x+2=14+(a+1+peso h x) by omega]
  exact g

#print axioms borde
#print axioms bordeF
end RamaImpar.PIP
