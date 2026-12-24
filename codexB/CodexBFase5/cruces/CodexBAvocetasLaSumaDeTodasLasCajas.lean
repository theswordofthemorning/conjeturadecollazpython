import CodexBAvocetasElAhorroPagaLaDistancia

/- Codex B · R1312 · Avocetas. Se suman todos los posibles cortes sin imponer disjunción entre sus códigos. -/
namespace CodexBAvocetasLaSumaDeTodasLasCajas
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

theorem todas (a : 2^d≤3^w) (L : ℕ) :
    4^L*(perdidas d w L).card≤(d+1)^2*(w*(3^L*d.choose w)) := by
  have h := proporcion a
  let f (b : ℕ × ℕ) := caja d w b.1 b.2
  have g : (perdidas d w L).card≤∑b∈indices d L,(f b).card := card_biUnion_le
  refine (Nat.mul_le_mul_left _ g).trans ?_
  rw [Finset.mul_sum]
  have b : ∀p∈indices d L, 4^L*(f p).card≤w*(3^L*d.choose w) := by
    rintro ⟨j,e⟩ v
    obtain ⟨l,t⟩ := mem_filter.mp (mem_product.mp v).2
    exact reduce h (Nat.le_of_lt_succ (mem_range.mp l)) (Nat.le_of_lt t) j
  have r := sum_le_sum b
  rw [sum_const,smul_eq_mul] at r
  exact r.trans (Nat.mul_le_mul_right _ (total d L))

theorem mitad (a : 2^d≤3^w) (t : w≤d+1) (h : 2*(d+1)^4*3^L≤4^L) :
    2*(d+1)*(perdidas d w L).card≤d.choose w := by
  have l := (todas a L).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t))
  have b := (Nat.mul_le_mul_right (perdidas d w L).card h).trans l
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(d+1)^3*3^L)
  convert b using 1 <;> ring

end CodexBAvocetasLaSumaDeTodasLasCajas
#print axioms CodexBAvocetasLaSumaDeTodasLasCajas.todas
#print axioms CodexBAvocetasLaSumaDeTodasLasCajas.mitad
