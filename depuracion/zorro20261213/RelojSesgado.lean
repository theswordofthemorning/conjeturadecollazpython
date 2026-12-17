/- La transición de dos relojes y los márgenes del cálculo sesgado.
   La tabla de esperanzas se evalúa por separado. -/
import SufijoVisitante
namespace RelojSesgado

-- Se parte de x=A*y+d. Las dos fórmulas para un paso están multiplicadas por dos.
theorem paso {x y A d u v x' y' A' d' a b : Int}
    (h : x=A*y+d) (i : 2*x'=a*x+u) (j : 2*y'=b*y+v)
    (k : a*A=A'*b) (l : 2*d'=a*d+u-A'*v) :
    x'=A'*y'+d' := by
  rw [h,Int.mul_add,← Int.mul_assoc,k,Int.mul_assoc] at i
  have r := congrArg (fun n => A'*n) j
  rw [Int.mul_add,Int.mul_left_comm A' 2] at r
  omega

-- El bit perdido alterna las dos posibilidades de la columna siguiente.
theorem alterna {d d' a b m : Int} (h : 2*d'=a*d+b) (t : Int) (g : a=2*t+1) :
    a*(d+2*m)+b=2*(d'+m+2*(t*m)) := by
  have y : a*m=2*(t*m)+m := by rw [g,Int.add_mul,Int.mul_assoc,Int.one_mul]
  rw [Int.mul_add,Int.mul_left_comm a 2,y]
  omega

-- J positivo. La potencia de tres sólo se necesita módulo 2^15.
theorem periodo : 3^8192%32768=1 := by decide +kernel

-- Encerrar el parámetro p₀ mediante L=log₂3 y comprobar el coste medio.
theorem constantes :
    2^79247 < 3^50000 ∧ 3^50000 < 2^79249 ∧
    (16*100000+960*62477)*79249 < 976*100000*50000 ∧
    (16*100000+960*62479)*79247 > 976*100000*50000 ∧
    1000*468860077 < 6*8192*10000000 ∧
    1900+2*27=1954 := by decide +kernel

-- d movimientos en n pasos, con un error común permitido en cada sentido.
theorem frecuencia {d n r : Nat}
    (u : 200000*d ≤ 101954*n+600*d+r)
    (v : 100000*n ≤ 200000*d+1954*n+600*d+r) :
    2000*d ≤ 1023*n+r ∧ 977*n ≤ 2000*d+r := by omega

theorem comparar {a b n r : Nat}
    (u : 2000*a ≤ 1023*n+r) (v : 977*n ≤ 2000*b+r) :
    1000*a ≤ 1000*b+23*n+r := by omega

-- 4/11 · (2/125 − 1/5000) − 23/4000 · 120/125 − 1/5000 = 7/275000.
theorem margen :
    4*79*5 = 23*66 + 55 + 7 ∧
    1000000 > 976000+200+15*1585 := by decide +kernel

#print axioms paso
#print axioms alterna
#print axioms periodo
#print axioms constantes
#print axioms frecuencia
#print axioms comparar
#print axioms margen
end RelojSesgado
