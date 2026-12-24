import CodexBAvocetasElMenorCocienteDeUnRecorrido

/- Codex B · R1301 · Avocetas. Rotación de un recorrido sin pérdida total para que ningún prefijo pierda. -/
namespace CodexBAvocetasEmpezarDespuesDelMinimo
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
open CodexBAvocetasElMenorCocienteDeUnRecorrido (Minimo corta_minimo sale regresa)

def Firme (d i : ℕ) := ∀n≤d, 2^n≤3^peso n i

noncomputable def giro (j k i : ℕ) := junta k j (iterar j i) i

theorem gira (a : Minimo (j+k) i j) (v : 2^(j+k)≤3^peso (j+k) i) :
    Firme (j+k) (giro j k i) := by
  intro n l
  unfold giro
  rcases le_total n k with h|h
  · rw [inicial h]
    exact sale a h
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [suma,inicial le_rfl,ultimo (by omega : b≤j)]
  exact regresa a v (by omega)

theorem regresa_giro (h : i<2^(j+k)) : giro k j (giro j k i)=i := by
  unfold giro
  have a := arma k j (iterar j i) i
  have b := arma j k (iterar k (junta k j (iterar j i) i)) (junta k j (iterar j i) i)
  apply separa b.1 h
  rw [parte,parte,b.2.1,b.2.2,a.2.1,a.2.2]

theorem peso_giro (j k i : ℕ) : peso (j+k) (giro j k i)=peso (j+k) i := by
  rw [giro,suma j k i,add_comm j k,conjunto,add_comm]

end CodexBAvocetasEmpezarDespuesDelMinimo
#print axioms CodexBAvocetasEmpezarDespuesDelMinimo.gira
#print axioms CodexBAvocetasEmpezarDespuesDelMinimo.regresa_giro
#print axioms CodexBAvocetasEmpezarDespuesDelMinimo.peso_giro
