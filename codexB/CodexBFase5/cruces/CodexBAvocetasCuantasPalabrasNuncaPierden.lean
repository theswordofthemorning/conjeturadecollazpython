import CodexBAvocetasEmpezarDespuesDelMinimo

/- Codex B · R1302 · Avocetas. Al menos una fracción inversa en la longitud se mantiene sobre la diagonal multiplicativa. -/
namespace CodexBAvocetasCuantasPalabrasNuncaPierden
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

noncomputable def firmes (d w : ℕ) : Finset ℕ := by
  classical
  exact (pesados d w).filter (Firme d)

theorem firma (d w i : ℕ) : i∈firmes d w ↔ i<2^d ∧ peso d i=w ∧ Firme d i := by
  classical
  rw [firmes,mem_filter,miembro,and_assoc]

theorem recupera (a : 2^d≤3^w) : pesados d w⊆
    (range (d+1) ×ˢ firmes d w).image (fun z=>giro (d-z.1) z.1 z.2) := by
  intro i t
  obtain ⟨h,b⟩ := (miembro ..).mp t
  obtain ⟨j,l,u⟩ := corta_minimo d i
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  refine mem_image.mpr ⟨(j,giro j k i),mem_product.mpr ⟨mem_range.mpr (by omega : j<j+k+1),
    (firma ..).mpr ⟨?_,(peso_giro ..).trans b,gira u (by rwa [b])⟩⟩,?_⟩
  · rw [add_comm j k]
    exact (arma k j _ _).1
  change giro (j+k-j) j (giro j k i)=i
  rw [Nat.add_sub_cancel_left,regresa_giro h]

theorem muchos (a : 2^d≤3^w) : d.choose w≤(d+1)*(firmes d w).card := by
  have b := (card_le_card (recupera a)).trans card_image_le
  rwa [binomial,card_product,card_range] at b

end CodexBAvocetasCuantasPalabrasNuncaPierden
#print axioms CodexBAvocetasCuantasPalabrasNuncaPierden.firma
#print axioms CodexBAvocetasCuantasPalabrasNuncaPierden.recupera
#print axioms CodexBAvocetasCuantasPalabrasNuncaPierden.muchos
