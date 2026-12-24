import CodexBAvocetasTodasLasPerdidasDelMaximo

/- Codex B · R1310 · Avocetas. El cociente de dos coeficientes consecutivos da una caída uniforme incluso al guardar un bit. -/
namespace CodexBAvocetasElPrecioDeQuitarUnaFecha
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

theorem proporcion (a : 2^d≤3^w) : 5*d≤8*w := by
  by_contra! l
  have v := Nat.pow_le_pow_left a 5
  rw [←pow_mul,←pow_mul,mul_comm d,mul_comm w 5,pow_mul 3] at v
  have c : (3^5)^w≤(2^8)^w := Nat.pow_le_pow_left (by decide) _
  rw [←pow_mul 2] at c
  exact (Nat.pow_lt_pow_right (by decide : 1<2) l).not_ge (v.trans c)

theorem menos (h : 5*(n+1)≤8*w) : 8*n.choose w≤3*(n+1).choose w := by
  have l : 8*(n+1-w)≤3*(n+1) := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
  rw [mul_assoc,Nat.choose_mul_succ_eq]
  have b := Nat.mul_le_mul_left ((n+1).choose w) l
  simpa only [Nat.succ_eq_add_one,mul_assoc,mul_comm,mul_left_comm] using b

theorem quita (h : 5*d≤8*w) (l : e≤d) :
    8^e*(d-e).choose w≤3^e*d.choose w := by
  induction e with
  | zero => simp
  | succ e ih =>
    have q := menos (show 5*(d-(e+1)+1)≤8*w by omega)
    rw [show d-(e+1)+1=d-e by omega] at q
    rw [pow_succ, pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ q).trans (by
      rw [mul_left_comm, mul_assoc]
      exact Nat.mul_le_mul_left _ (ih (by omega)))

end CodexBAvocetasElPrecioDeQuitarUnaFecha
#print axioms CodexBAvocetasElPrecioDeQuitarUnaFecha.proporcion
#print axioms CodexBAvocetasElPrecioDeQuitarUnaFecha.menos
#print axioms CodexBAvocetasElPrecioDeQuitarUnaFecha.quita
