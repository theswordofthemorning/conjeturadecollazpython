import PrecioDeSalida

namespace CuatroPruebas
open Salidas Reinicios Letras Raices QuinceMenos Precio HuellaPar RelojPar
variable {x y j l p e g u s n z t a b : ℕ}

theorem directa (hm : Minimo x) (hx : 1 < x) (hj : 19 ≤ j) (hl : l ≤ 17)
    (hy : 0 < y) (h : iterar l y = iterar j x) :
    peso l y + umbral (j-l) ≤ peso j x :=
  AlturaInversa.diferencia (by omega) (by omega) hx hm hy h

theorem al_impar (hm : Minimo x) (hx : 1 < x) (hj : 19 ≤ j) (hl : l ≤ 17)
    (hy : 0 < y) (ho : iterar j x%2=1) (h : iterar l y = 3*iterar j x+1) :
    peso l y + umbral (j-l) ≤ peso j x + 1 := by
  apply prueba (a:=1) (b:=j+1) (e:=0) hm hx hj hl hy
  · rw [h,sumar j 1]
    change T (3*iterar j x+1) = T (iterar j x)
    simp only [T]
    split <;> split <;> omega
  · rw [h,pow_zero,one_mul,pow_one]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) (dos_unidades hm hx j)

theorem izquierda (hm : Minimo x) (hx : 1 < x) (hj : 19 ≤ j) (hl : l ≤ 17)
    (hy : 0 < y) (h : iterar l y = (iterar j x-1)/2)
    (hr : iterar j x+1 = 2^(s+1)*u) (hu : u%2=1)
    (hs : iterar (s+1) (iterar j x)%4=0) :
    peso l y + umbral (j+1-l) ≤ peso j x := by
  apply prueba (a:=s+1+1) (b:=j+(s+1+2)) (g:=0) hm hx hj hl hy
  · have hq : (iterar j x-1)%2=0 := by rw [pow_succ',mul_assoc] at hr; omega
    have hd := resuelve (D:=0) (y:=3*iterar j x+2) hr hu rfl
    rcases hd with u|v
    · rw [sumar j (s+1+2),u.2,h,←show T (iterar j x-1)=(iterar j x-1)/2 by
        rw [T,ite_eq_left hq]]
      rfl
    · have := v.1
      omega
  · rw [h,pow_one,pow_zero,one_mul]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem derecha (hm : Minimo x) (hx : 1 < x) (hj : 19 ≤ j) (hl : l ≤ 17)
    (hy : 0 < y) (h : iterar l y = 3*iterar j x+2)
    (hr : iterar j x+1 = 2^(s+1)*u) (hu : u%2=1)
    (hs : iterar (s+1) (iterar j x)%4=2) :
    peso l y + umbral (j-l) ≤ peso j x + 1 := by
  apply prueba (a:=s+1+2) (b:=j+(s+1+2)) (e:=0) hm hx hj hl hy
  · rcases resuelve hr hu h with u|v
    · have := u.1
      omega
    · rw [sumar j (s+1+2),←sumar l (s+1+2),v.2]
  · rw [h,pow_zero,one_mul,pow_one]
    exact dos_unidades hm hx j

end CuatroPruebas

#print axioms CuatroPruebas.directa
#print axioms CuatroPruebas.al_impar
#print axioms CuatroPruebas.izquierda
#print axioms CuatroPruebas.derecha
