import CodexBAvocetasLaParteDelErrorQueQueda

/- Codex B · R1306 · Avocetas. Un nivel alto obliga a acortar el sufijo y acota el error que hay que guardar. -/
namespace CodexBAvocetasUnMaximoExcesivoAhorraAltura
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

theorem costes (a : i∈firmes (j+k) w) (b : peso k (iterar j i)=u)
    (t : 2^L*3^w<nivel (j+k) y u) (h : altura y u+e=k) :
    L<e ∧ 3^w<2^(j+e)*3^u := by
  rw [nivel,show j+k-altura y u=j+e by omega,mul_comm (3^u)] at t
  refine ⟨?_,lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity : 0<2^L)) t⟩
  obtain ⟨_,f,v⟩ := (firma ..).mp a
  have r := v j (by omega)
  rw [suma,b] at f
  by_contra! l
  have m := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) l) r
  have c := Nat.mul_le_mul_right (3^u) m
  rw [mul_comm (2^e),←pow_add,mul_assoc (2^L),←pow_add,f] at c
  exact t.not_ge c

theorem precio (a : i∈firmes (j+k) w) (p : 0<w) (v : 3^w<2^(j+e)*3^u) :
    extra k (iterar j i%2^k)/3^u<w*2^e := by
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0<3^u)).mpr
  suffices h : 2^j*extra k (iterar j i%2^k)<2^j*(w*2^e*3^u) from Nat.lt_of_mul_lt_mul_left h
  have c := (carga a p).trans_le (Nat.mul_le_mul_left w v.le)
  rw [pow_add] at c
  convert c using 1
  ring

end CodexBAvocetasUnMaximoExcesivoAhorraAltura
#print axioms CodexBAvocetasUnMaximoExcesivoAhorraAltura.costes
#print axioms CodexBAvocetasUnMaximoExcesivoAhorraAltura.precio
