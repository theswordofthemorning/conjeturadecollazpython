import CodexBAvocetasLaVentanaDeUnaPalabraFirme

/- Codex B · R1304 · Avocetas. Cualquier peso del sufijo se realiza cortando la propia trayectoria. -/
namespace CodexBAvocetasElPesoElegidoAlFinal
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

theorem corta_peso (l : u≤peso d i) :
    ∃j k, j+k=d ∧ peso k (iterar j i)=u := by
  induction d generalizing i with
  | zero =>
    rw [peso] at l
    exact ⟨0,0,rfl,by rw [peso]; omega⟩
  | succ d ih =>
    rcases l.eq_or_lt with e|e
    · exact ⟨0,d+1,by omega,by rw [iterar]; exact e.symm⟩
    rw [peso] at e
    obtain ⟨j,k,a,b⟩ := ih (i:=T i) (by omega)
    exact ⟨j+1,k,by omega,by rw [iterar];exact b⟩

theorem sufijo (f : Firma (j+k) i w y) (t : peso k (iterar j i)=u) :
    Firma k (iterar j i%2^k) u (y%3^u) ∧ altura y u≤k := by
  have b := f.valor
  rw [sumar] at b
  have a := (inversa t b).1
  have l := f.cuenta
  rw [suma,t] at l
  exact ⟨a,(origen f (by omega : u≤w) k).mp ⟨_,a⟩⟩

theorem otro (f : Firma d i w y) (l : u≤w) :
    ∃b, Firma (altura y u) b u (y%3^u) :=
  (origen f l _).mpr le_rfl

end CodexBAvocetasElPesoElegidoAlFinal
#print axioms CodexBAvocetasElPesoElegidoAlFinal.corta_peso
#print axioms CodexBAvocetasElPesoElegidoAlFinal.sufijo
#print axioms CodexBAvocetasElPesoElegidoAlFinal.otro
