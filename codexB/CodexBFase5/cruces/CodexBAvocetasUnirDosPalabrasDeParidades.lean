import CodexBAvocetasSepararDosPalabrasDeParidades

/- Codex B · R1297 · Avocetas. Toda pareja de índices de dos tramos admite un único índice conjunto y se suman los pesos. -/
namespace CodexBAvocetasUnirDosPalabrasDeParidades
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

theorem existe (j k a b : ℕ) :
    ∃i<2^(j+k), parte j k i=(a%2^j,b%2^k) := by
  have h : (a%2^j,b%2^k)∈range (2^j) ×ˢ range (2^k) :=
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
      mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  rw [←todos] at h
  obtain ⟨i,v,t⟩ := mem_image.mp h
  exact ⟨i,mem_range.mp v,t⟩

noncomputable def junta (j k a b : ℕ) : ℕ := Classical.choose (existe j k a b)

theorem arma (j k a b : ℕ) :
    junta j k a b<2^(j+k) ∧ junta j k a b%2^j=a%2^j ∧
      iterar j (junta j k a b)%2^k=b%2^k := by
  have g := Classical.choose_spec (existe j k a b)
  rw [parte,Prod.mk.injEq] at g
  exact g

theorem vuelve (v : i<2^(j+k)) : junta j k i (iterar j i)=i := by
  have h := arma j k i (iterar j i)
  exact separa h.1 v (by rw [parte,parte,h.2.1,h.2.2])

theorem inicial (l : n≤j) (k a b : ℕ) : peso n (junta j k a b)=peso n a :=
  (iguales (arma j k a b).2.1 l).1

theorem ultimo (l : n≤k) (j a b : ℕ) : peso n (iterar j (junta j k a b))=peso n b :=
  (iguales (arma j k a b).2.2 l).1

theorem conjunto (j k a b : ℕ) : peso (j+k) (junta j k a b)=peso j a+peso k b := by
  rw [suma,inicial le_rfl,ultimo le_rfl]

end CodexBAvocetasUnirDosPalabrasDeParidades
#print axioms CodexBAvocetasUnirDosPalabrasDeParidades.existe
#print axioms CodexBAvocetasUnirDosPalabrasDeParidades.arma
#print axioms CodexBAvocetasUnirDosPalabrasDeParidades.vuelve
#print axioms CodexBAvocetasUnirDosPalabrasDeParidades.inicial
#print axioms CodexBAvocetasUnirDosPalabrasDeParidades.ultimo
#print axioms CodexBAvocetasUnirDosPalabrasDeParidades.conjunto
