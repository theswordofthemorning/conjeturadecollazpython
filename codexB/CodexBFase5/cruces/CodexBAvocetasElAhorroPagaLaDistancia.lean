import CodexBAvocetasElPrecioDeQuitarUnaFecha

/- Codex B · R1311 · Avocetas. El coste de recuperar la palabra larga deja una ganancia de al menos cuatro tercios por fecha. -/
namespace CodexBAvocetasElAhorroPagaLaDistancia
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
open CodexBAvocetasElPesoElegidoAlFinal (corta_peso sufijo otro)
open CodexBAvocetasLaParteDelErrorQueQueda (carga)
open CodexBAvocetasUnMaximoExcesivoAhorraAltura (costes precio)
open CodexBAvocetasVolverALaPalabraLarga (descifra lee mismo_peso)
open CodexBAvocetasLaCajaDeLasPalabrasRecortadas (caja cabe)
open CodexBAvocetasTodasLasPerdidasDelMaximo (indices perdidas total quedan)
open CodexBAvocetasElPrecioDeQuitarUnaFecha (proporcion menos quita)

theorem paga (h : 5*d≤8*w) (l : e≤d) (a : L≤e) :
    4^L*((d-e).choose w*2^e)≤3^L*d.choose w := by
  have b : 4^e*((d-e).choose w*2^e)≤3^e*d.choose w := by
    rw [mul_comm ((d-e).choose w),←mul_assoc,←mul_pow]
    exact quita h l
  obtain ⟨z,eq⟩ := Nat.exists_eq_add_of_le a
  have c : 3^e≤3^L*4^z := by
    rw [eq,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have t := b.trans (Nat.mul_le_mul_right _ c)
  rw [show 4^e=4^L*4^z by rw [eq,pow_add],mul_right_comm,mul_right_comm (3^L)] at t
  exact Nat.le_of_mul_le_mul_right t (by positivity)

theorem reduce (h : 5*d≤8*w) (l : e≤d) (a : L≤e) (j : ℕ) :
    4^L*(caja d w j e).card≤w*(3^L*d.choose w) := by
  refine (Nat.mul_le_mul_left _ (cabe ..)).trans ?_
  have b := Nat.mul_le_mul_left w (paga h l a)
  convert b using 1
  ring

end CodexBAvocetasElAhorroPagaLaDistancia
#print axioms CodexBAvocetasElAhorroPagaLaDistancia.paga
#print axioms CodexBAvocetasElAhorroPagaLaDistancia.reduce
