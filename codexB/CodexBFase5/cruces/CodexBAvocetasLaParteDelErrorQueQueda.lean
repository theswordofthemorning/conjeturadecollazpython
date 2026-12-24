import CodexBAvocetasElPesoElegidoAlFinal

/- Codex B · R1305 · Avocetas. La constante afín del sufijo entra multiplicada por una potencia de dos en la del recorrido completo. -/
namespace CodexBAvocetasLaParteDelErrorQueQueda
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
open CodexBAvocetasElMenorCocienteDeUnRecorrido (corta_minimo)
open CodexBAvocetasEmpezarDespuesDelMinimo (Firme giro gira regresa_giro peso_giro)
open CodexBAvocetasCuantasPalabrasNuncaPierden (firmes firma muchos)
open CodexBAvocetasLaVentanaDeUnaPalabraFirme (resiste copia buenas caben)

theorem error (j k i : ℕ) : extra (j+k) i=
    3^peso k (iterar j i)*extra j i+2^j*extra k (iterar j i) := by
  have h := identidad (j+k) i
  rw [sumar,pow_add,mul_assoc,identidad,suma,pow_add] at h
  have a := identidad j i
  suffices he : 3^peso j i*3^peso k (iterar j i)*i+extra (j+k) i=
      3^peso j i*3^peso k (iterar j i)*i+
      (3^peso k (iterar j i)*extra j i+2^j*extra k (iterar j i)) from Nat.add_left_cancel he
  rw [←h]
  calc
    _ = 3^peso k (iterar j i)*(2^j*iterar j i)+2^j*extra k (iterar j i) := by ring
    _ = _ := by rw [a];ring

theorem reduce (k x : ℕ) : extra k (x%2^k)=extra k x :=
  (iguales (by rw [Nat.ModEq,Nat.mod_mod] : x%2^k≡x [MOD 2^k]) le_rfl).2

theorem carga (v : i∈firmes (j+k) w) (p : 0<w) :
    2^j*extra k (iterar j i%2^k)<w*3^w := by
  obtain ⟨f,t⟩ := copia v
  have b := bajo f t p
  rw [error] at b
  rw [reduce]
  exact (Nat.le_add_left _ _).trans_lt b

end CodexBAvocetasLaParteDelErrorQueQueda
#print axioms CodexBAvocetasLaParteDelErrorQueQueda.error
#print axioms CodexBAvocetasLaParteDelErrorQueQueda.reduce
#print axioms CodexBAvocetasLaParteDelErrorQueQueda.carga
