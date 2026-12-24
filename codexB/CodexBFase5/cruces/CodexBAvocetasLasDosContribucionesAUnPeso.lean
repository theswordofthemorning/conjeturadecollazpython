import CodexBAvocetasUnirDosPalabrasDeParidades

/- Codex B · R1298 · Avocetas. Un bit alto genera una continuación de cada paridad, cualquiera que sea el prefijo. -/
namespace CodexBAvocetasLasDosContribucionesAUnPeso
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

def pesados (d w : ℕ) : Finset ℕ := (range (2^d)).filter fun i=>peso d i=w

theorem miembro (d w i : ℕ) : i∈pesados d w ↔ i<2^d ∧ peso d i=w := by
  rw [pesados,mem_filter,mem_range]

def cuenta (d w i : ℕ) := if peso d i=w then 1 else 0

theorem dos (d w i : ℕ) :
    cuenta (d+1) w i+cuenta (d+1) w (2^d+i)=
      cuenta d w i+(if peso d i+1=w then 1 else 0) := by
  have h := alzar d i 1
  rw [mul_one,mul_one] at h
  have r : iterar d i%2+(iterar d i+3^peso d i)%2=1 := by
    have u := impar (peso d i)
    omega
  unfold cuenta
  rw [add_comm (2^d),partes,partes,h.1,h.2]
  rcases Nat.mod_two_eq_zero_or_one (iterar d i) with t|t
  · rw [t,show (iterar d i+3^peso d i)%2=1 by omega,add_zero]
  rw [t,show (iterar d i+3^peso d i)%2=0 by omega,add_zero,add_comm]

theorem paso (d w : ℕ) : (pesados (d+1) w).card=(pesados d w).card+
    ∑ i∈range (2^d), if peso d i+1=w then 1 else 0 := by
  simp only [pesados,card_filter]
  rw [pow_succ,Nat.mul_two,sum_range_add,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl (fun i _=>dos d w i)

end CodexBAvocetasLasDosContribucionesAUnPeso
#print axioms CodexBAvocetasLasDosContribucionesAUnPeso.miembro
#print axioms CodexBAvocetasLasDosContribucionesAUnPeso.dos
#print axioms CodexBAvocetasLasDosContribucionesAUnPeso.paso
