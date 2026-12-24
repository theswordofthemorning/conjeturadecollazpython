import CodexBAvocetasVolverALaPalabraLarga

/- Codex B · R1308 · Avocetas. Para cada corte y ahorro se usa una palabra más corta del mismo peso y un entero acotado. -/
namespace CodexBAvocetasLaCajaDeLasPalabrasRecortadas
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

noncomputable def caja (d w j e : ℕ) : Finset ℕ :=
  (pesados (d-e) w ×ˢ range (w*2^e)).image
    (fun x=>descifra j (d-j) (d-j-e) x.1 x.2)

theorem cabe (d w j e : ℕ) : (caja d w j e).card≤(d-e).choose w*(w*2^e) := by
  unfold caja
  exact card_image_le.trans (by rw [card_product,card_range,binomial])

theorem guarda (a : i∈firmes (j+k) w) (p : 0<w) (b : peso k (iterar j i)=u)
    (t : 2^L*3^w<nivel (j+k) (iterar (j+k) i) u) :
    ∃e≤j+k, L<e ∧ i∈caja (j+k) w j e := by
  have f := (copia a).1
  have l := f.cuenta
  rw [suma,b] at l
  obtain ⟨g,h⟩ := sufijo f b
  obtain ⟨x,r⟩ := otro f (by omega : u≤w)
  obtain ⟨e,eq⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨q,m⟩ := costes a b t eq.symm
  have c := precio a p m
  refine ⟨e,by omega,q,?_⟩
  rw [caja,Nat.add_sub_cancel_left,
      show k-e=altura (iterar (j+k) i) u by omega,
      show j+k-e=j+altura (iterar (j+k) i) u by omega]
  exact mem_image.mpr ⟨(_, _),mem_product.mpr
    ⟨mismo_peso r f.cuenta b,mem_range.mpr c⟩,lee r g f.bajo⟩

end CodexBAvocetasLaCajaDeLasPalabrasRecortadas
#print axioms CodexBAvocetasLaCajaDeLasPalabrasRecortadas.cabe
#print axioms CodexBAvocetasLaCajaDeLasPalabrasRecortadas.guarda
