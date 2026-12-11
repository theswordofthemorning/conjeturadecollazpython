import CigarrasOrdenCola

namespace CigarrasClaseCompleta

/-- Numerador de U_j sobre 3^s. La igualdad con B_j+2^j-3^s se
    propaga con el bit físico: en un paso par se cobra la inversa de la pendiente. -/
theorem telescopio_par (u b : ℤ) (j s : ℕ)
    (h : u = b + 2^j - 3^s) : u + 2^j = b+2^(j+1)-3^s := by
  rw [h, pow_succ]
  ring

theorem telescopio_impar (u b : ℤ) (j s : ℕ)
    (h : u = b + 2^j - 3^s) : 3*u = (3*b+2^j)+2^(j+1)-3^(s+1) := by
  rw [h, pow_succ, pow_succ]
  ring

/-- A peso igual, una cita equivale a la identidad de los aditivos.
    La semilla de referencia puede ser cualquier entero. -/
theorem fusion_aditivos (x d b c : ℤ) (s : ℕ) :
    3^s*x+b = 3^s*(x+d)+c ↔ 3^s*d=b-c := by constructor <;> intro h <;> linarith

theorem fusion_y_suma_par (d b c u v : ℤ) (j s : ℕ)
    (hu : u=b+2^j-3^s) (hv : v=c+2^j-3^s) (h : 3^s*d=b-c) :
    3^s*d=u-v := by linarith

/-- Al concatenar, una diferencia del prefijo se inserta en los dígitos
    ternarios superiores del cilindro de llegada. -/
theorem diferencia_concatenada (b c p q : ℤ) (h s t : ℕ) (u v : ℤ)
    (hbc : b-c=3^s*u) (hpq : p-q=3^t*v) :
    (3^t*b+2^h*p)-(3^t*c+2^h*q) = 3^(s+t)*u+3^t*2^h*v := by
  calc
    _ = 3^t*(b-c) + 2^h*(p-q) := by ring
    _ = _ := by rw [hbc,hpq,pow_add]; ring

end CigarrasClaseCompleta

#print axioms CigarrasClaseCompleta.telescopio_par
#print axioms CigarrasClaseCompleta.telescopio_impar
#print axioms CigarrasClaseCompleta.fusion_aditivos
#print axioms CigarrasClaseCompleta.fusion_y_suma_par
#print axioms CigarrasClaseCompleta.diferencia_concatenada
