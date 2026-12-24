import CodexBAvocetasLaSumaDeTodasLasCajas

/- Codex B · R1313 · Avocetas. Desigualdad inferior con parámetros libres y coste polinomial. -/
namespace CodexBAvocetasElBinomialSeRecuperaConRecords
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
open CodexBAvocetasElAhorroPagaLaDistancia (paga reduce)
open CodexBAvocetasLaSumaDeTodasLasCajas (todas mitad)

theorem aproxima (a : 2^d≤3^w) (p : 0<w) (h : 2*(d+1)^4*3^L≤4^L) :
    d.choose w≤2*(d+1)*(w*(records (d+2*L)).card) := by
  by_cases l : w≤d+1
  · have c := quedan p a L
    have b := mitad a l h
    rw [mul_add] at c
    rw [mul_assoc] at b ⊢
    omega
  rw [Nat.choose_eq_zero_of_lt (by omega : d<w)]
  omega

end CodexBAvocetasElBinomialSeRecuperaConRecords
#print axioms CodexBAvocetasElBinomialSeRecuperaConRecords.aproxima
