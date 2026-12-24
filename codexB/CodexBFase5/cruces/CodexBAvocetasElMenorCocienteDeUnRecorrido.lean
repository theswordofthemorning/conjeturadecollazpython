import CodexBAvocetasCuantasPalabrasTienenCadaPeso

/- Codex B · R1300 · Avocetas. Un corte minimiza simultáneamente el cociente ternario y binario contra todos los prefijos. -/
namespace CodexBAvocetasElMenorCocienteDeUnRecorrido
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho partes impar)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste fuerte)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasElAhorroDelPrimerImpar (bajo)
open CodexBAvocetasLaVentanaDeLasCopias (centro indice cerca)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasLosDosCocientesDeUnaVisita (inversa corta)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico alcanza)
open CodexBAvocetasLasListasQueSeCuentan (records pendientes cotas conserva)
open CodexBAvocetasLasSalidasSeInyectanEnLosRecords (aqui salidas)
open CodexBAvocetasLasSalidasDeMaximoLimitado (suaves cantidad)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasSepararDosPalabrasDeParidades (parte separa todos)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma vuelve inicial ultimo conjunto)
open CodexBAvocetasLasDosContribucionesAUnPeso (pesados miembro)
open CodexBAvocetasCuantasPalabrasTienenCadaPeso (binomial)

def base (d i j : ℕ) := 3^peso j i*2^(d-j)

def Minimo (d i j : ℕ) := ∀n≤d, 3^peso j i*2^n≤3^peso n i*2^j

theorem normal (l : j≤d) (i t : ℕ) :
    base d i j*2^(j+t)=3^peso j i*2^t*2^d := by
  rw [base,pow_add,mul_assoc,←mul_assoc (2^(d-j)),←pow_add,
    Nat.sub_add_cancel l]
  ring

theorem corta_minimo (d i : ℕ) : ∃j≤d, Minimo d i j := by
  have a : (range (d+1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨j,v,t⟩ := exists_min_image _ (base d i) a
  have u : j≤d := Nat.le_of_lt_succ (mem_range.mp v)
  refine ⟨j,u,fun n h=>?_⟩
  have b := Nat.mul_le_mul_right (2^(j+n)) (t n (mem_range.mpr (by omega)))
  rw [normal u,add_comm j n,normal h] at b
  exact Nat.le_of_mul_le_mul_right b (by positivity)

theorem sale (a : Minimo (j+k) i j) (l : n≤k) : 2^n≤3^peso n (iterar j i) := by
  have b := a (j+n) (by omega)
  rw [suma,pow_add,pow_add] at b
  suffices h : (3^peso j i*2^j)*2^n≤(3^peso j i*2^j)*3^peso n (iterar j i) from
    Nat.le_of_mul_le_mul_left h (by positivity)
  convert b using 1 <;> ring

theorem regresa (a : Minimo (j+k) i j) (v : 2^(j+k)≤3^peso (j+k) i)
    (l : n≤j) : 2^(k+n)≤3^(peso k (iterar j i)+peso n i) := by
  have b := Nat.mul_le_mul v (a n (by omega))
  rw [suma,pow_add,pow_add] at b
  rw [pow_add,pow_add]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^j*3^peso j i)
  convert b using 1 <;> ring

end CodexBAvocetasElMenorCocienteDeUnRecorrido
#print axioms CodexBAvocetasElMenorCocienteDeUnRecorrido.normal
#print axioms CodexBAvocetasElMenorCocienteDeUnRecorrido.corta_minimo
#print axioms CodexBAvocetasElMenorCocienteDeUnRecorrido.sale
#print axioms CodexBAvocetasElMenorCocienteDeUnRecorrido.regresa
