import PendienteInversa
import ColumnasPar

/-! Mantener las cuatro comparaciones de altura más allá del corte 389.
El factor de dos unidades absorbe hasta +2 en la salida 3Z+2. -/
namespace CuatroPruebas
open Salidas Reinicios Letras Raices QuinceMenos Precio HuellaPar RelojPar
variable {x y j l p e g u s n z t a b : ℕ}

theorem potencia (hm : Minimo x) (hx : 1 < x) (hl : l ≤ j+e) (hy : x ≤ y)
    (hv : 2^e * iterar l y * B^2 ≤ 3^g * iterar j x * (B+1)^2) :
    3^peso l y * (2^(j+e-l)*B^(j+2)) ≤ 3^(peso j x+g)*(B+1)^(j+2) := by
  have h := (Nat.mul_le_mul_left (3^peso l y) hy).trans (inferior l y)
  have k := precio_minimo hx hm j
  rw [mul_pow] at k
  apply Nat.le_of_mul_le_mul_right _ hm.1
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^l)
  calc
    _ = (3^peso l y*x) * (2^(j+e) * B^(j+2)) := by
      rw [show (2:ℕ)^(j+e)=2^l*2^(j+e-l) by rw [←pow_add,Nat.add_sub_of_le hl]]
      ac_rfl
    _ ≤ (2^l * iterar l y) * (2^(j+e) * B^(j+2)) := Nat.mul_le_mul_right _ h
    _ = (2^e * iterar l y * B^2) * (2^l * 2^j * B^j) := by rw [pow_add,pow_add]; ac_rfl
    _ ≤ (3^g * iterar j x * (B+1)^2) * (2^l * 2^j * B^j) := Nat.mul_le_mul_right _ hv
    _ = (2^j*B^j*iterar j x) * (2^l*3^g*(B+1)^2) := by ac_rfl
    _ ≤ (3^peso j x * (B+1)^j * x) * (2^l*3^g*(B+1)^2) := Nat.mul_le_mul_right _ k
    _ = _ := by rw [pow_add,pow_add]; ac_rfl

theorem prueba (hm : Minimo x) (hx : 1 < x) (hj : 19 ≤ j) (hl : l ≤ 17)
    (hy : 0 < y) (h : iterar a (iterar l y) = iterar b x)
    (hv : 2^e * iterar l y * B^2 ≤ 3^g * iterar j x * (B+1)^2) :
    peso l y + umbral (j+e-l) ≤ peso j x + g := by
  rw [← sumar] at h
  have d := hm.2 _ hy (encuentro h.symm)
  have q := potencia hm hx (by omega) d hv
  have f : peso j x+g ≤ peso l y + (peso j x+g-peso l y) := by omega
  have m := Nat.mul_le_mul_right ((B+1)^(j+2)) (Nat.pow_le_pow_right (by decide : 0<3) f)
  rw [pow_add (3:ℕ) (peso l y),mul_assoc] at m
  have k := Nat.le_of_mul_le_mul_left (le_trans q m) (by positivity)
  have t := AlturaInversa.extender (j:=j+2) (by omega) (by omega) k
  have h1 : 0 < umbral (j+e-l) := by unfold umbral; omega
  omega

theorem dos_unidades (hm : Minimo x) (hx : 1 < x) (j : ℕ) :
    (3*iterar j x+2)*B^2 ≤ 3*iterar j x*(B+1)^2 := by
  have h := (borde hx hm).trans
    (hm.2 _ (BasesPadres.positivo j _ hm.1) (QuinceMenos.encuentro (i:=j) (j:=0) rfl))
  unfold B
  omega

end CuatroPruebas

#print axioms CuatroPruebas.potencia
#print axioms CuatroPruebas.prueba
#print axioms CuatroPruebas.dos_unidades
