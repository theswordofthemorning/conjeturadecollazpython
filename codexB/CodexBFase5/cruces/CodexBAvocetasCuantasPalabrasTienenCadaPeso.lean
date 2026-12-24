import CodexBAvocetasLasDosContribucionesAUnPeso

/- Codex B · R1299 · Avocetas. En todo el tablero las multiplicidades de los pesos son los coeficientes binomiales. -/
namespace CodexBAvocetasCuantasPalabrasTienenCadaPeso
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
open CodexBAvocetasLasDosContribucionesAUnPeso (pesados miembro paso)

theorem nulo (d : ℕ) : (pesados d 0).card=1 := by
  induction d with
  | zero => simp [pesados,peso]
  | succ d ih => simp [paso d 0,ih]

theorem sube (d w : ℕ) : (pesados (d+1) (w+1)).card=
    (pesados d w).card+(pesados d (w+1)).card := by
  rw [paso,add_comm]
  simp only [Nat.succ.injEq, pesados,card_filter]

theorem binomial (d w : ℕ) : (pesados d w).card=d.choose w := by
  induction d generalizing w with
  | zero =>
    cases w with
    | zero => simp [nulo]
    | succ w => simp [pesados,peso]
  | succ d ih =>
    cases w with
    | zero => simp [nulo]
    | succ w => rw [sube,ih,ih,Nat.choose_succ_succ]

end CodexBAvocetasCuantasPalabrasTienenCadaPeso
#print axioms CodexBAvocetasCuantasPalabrasTienenCadaPeso.nulo
#print axioms CodexBAvocetasCuantasPalabrasTienenCadaPeso.sube
#print axioms CodexBAvocetasCuantasPalabrasTienenCadaPeso.binomial
