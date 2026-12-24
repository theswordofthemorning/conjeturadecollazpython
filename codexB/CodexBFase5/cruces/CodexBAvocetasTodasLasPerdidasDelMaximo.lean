import CodexBAvocetasLaCajaDeLasPalabrasRecortadas

/- Codex B · R1309 · Avocetas. Toda palabra firme está en la parte buena o en una de las cajas de ahorro grande. -/
namespace CodexBAvocetasTodasLasPerdidasDelMaximo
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
open CodexBAvocetasLaCajaDeLasPalabrasRecortadas (caja cabe guarda)

def indices (d L : ℕ) :=
  range (d+1) ×ˢ (range (d+1)).filter fun e=>L<e

noncomputable def perdidas (d w L : ℕ) : Finset ℕ :=
  (indices d L).biUnion fun p=>caja d w p.1 p.2

theorem total (d L : ℕ) : (indices d L).card≤(d+1)^2 := by
  rw [indices,card_product,card_range,pow_two]
  exact Nat.mul_le_mul_left _ ((card_filter_le ..).trans (by rw [card_range]))

theorem resto (p : 0<w) (d L : ℕ) :
    firmes d w⊆buenas d w L ∪ perdidas d w L := by
  intro i a
  by_cases h : pico d w (iterar d i)≤2^L*3^w
  · exact mem_union_left _ (mem_filter.mpr ⟨a,h⟩)
  apply mem_union_right
  obtain ⟨u,l,t⟩ := alcanza d w (iterar d i)
  rw [t] at h
  have v := (copia a).1.cuenta
  obtain ⟨j,k,rfl,b⟩ := corta_peso (show u≤peso d i by rwa [v])
  obtain ⟨e,c,m,g⟩ := guarda a p b (lt_of_not_ge h)
  exact mem_biUnion.mpr ⟨(j,e),mem_product.mpr
    ⟨mem_range.mpr (by omega : j<j+k+1),mem_filter.mpr
      ⟨mem_range.mpr (by omega : e<j+k+1),m⟩⟩,g⟩

theorem quedan (p : 0<w) (a : 2^d≤3^w) (L : ℕ) :
    d.choose w≤(d+1)*(w*(records (d+2*L)).card+(perdidas d w L).card) := by
  have c := (card_le_card (resto p d L)).trans (card_union_le ..)
  exact (muchos a).trans (Nat.mul_le_mul_left _ (c.trans (Nat.add_le_add_right (caben p d L) _)))

end CodexBAvocetasTodasLasPerdidasDelMaximo
#print axioms CodexBAvocetasTodasLasPerdidasDelMaximo.total
#print axioms CodexBAvocetasTodasLasPerdidasDelMaximo.resto
#print axioms CodexBAvocetasTodasLasPerdidasDelMaximo.quedan
