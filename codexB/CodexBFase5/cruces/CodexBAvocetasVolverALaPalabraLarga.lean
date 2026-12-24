import CodexBAvocetasUnMaximoExcesivoAhorraAltura

/- Codex B · R1307 · Avocetas. La palabra acortada, los dos tamaños y una distancia determinan toda la entrada. -/
namespace CodexBAvocetasVolverALaPalabraLarga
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

noncomputable def descifra (j k h c e : ℕ) : ℕ :=
  let b := iterar j c%2^h
  junta j k c (centro k (peso h b) (iterar h b)-e)

theorem lee (f : Firma h b u z) (g : Firma k (iterar j i%2^k) u z)
    (v : i<2^(j+k)) :
    descifra j k h (junta j h i b) (extra k (iterar j i%2^k)/3^u)=i := by
  have t := arma j h i b
  have l : iterar j (junta j h i b)%2^h=b := t.2.2.trans (Nat.mod_eq_of_lt f.bajo)
  unfold descifra
  dsimp only
  rw [l,f.cuenta,f.valor,indice g,Nat.add_sub_cancel]
  have a := arma j k (junta j h i b) (iterar j i%2^k)
  apply separa a.1 v
  rw [parte,parte,a.2.1,t.2.1,a.2.2,Nat.mod_mod]

theorem mismo_peso (f : Firma h b u z) (a : peso (j+k) i=w)
    (g : peso k (iterar j i)=u) : junta j h i b∈pesados (j+h) w := by
  rw [miembro,conjunto,f.cuenta]
  rw [suma,g] at a
  exact ⟨(arma ..).1,a⟩

end CodexBAvocetasVolverALaPalabraLarga
#print axioms CodexBAvocetasVolverALaPalabraLarga.lee
#print axioms CodexBAvocetasVolverALaPalabraLarga.mismo_peso
