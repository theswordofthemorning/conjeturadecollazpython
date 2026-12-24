import CodexBAvocetasLosRivalesQuePuedenGanar

/- Codex B · R1380 · Avocetas. La comparación contra los orígenes de cero a B también se hereda al cortar un prefijo. -/
namespace CodexBAvocetasUnConcursoEnUnIntervaloFinito
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina producto)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida Menor test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz corta_menor)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence no_baja copia_menor)
open CodexBAvocetasElPrimerIndiceElegido (primero marca menos creciente positivo)
open CodexBAvocetasCuantoTiempoEsperaElPrimerIndice (umbral)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa previa tercios origen)
open CodexBAvocetasLosRivalesQuePuedenGanar (cerca radio)

def Caja (B d n : ℕ) :=
  (∀k≤d, ∀x≤B, iterar k x=iterar d n → 2^d*3^peso k x≤2^k*3^peso d n) ∧
  (∀x≤B, peso d x=peso d n → iterar d x=iterar d n → n≤x)

theorem reduce (h : Elegida d n) (B : ℕ) : Caja B d n :=
  ⟨fun k l x _=>h.1 k l x,fun x _=>h.2 x⟩

theorem inicio (h : Caja B d n) (l : j≤d) : Caja B j n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  constructor
  · intro m a x t g
    have v := h.1 (m+k) (by omega) x t (by rw [sumar,g,sumar j])
    rw [pow_add,pow_add,suma,suma j,g,pow_add,pow_add] at v
    have b : 2^j*3^peso m x*(2^k*3^peso k (iterar j n))≤
        2^m*3^peso j n*(2^k*3^peso k (iterar j n)) := by
      convert v using 1 <;> ring
    exact Nat.le_of_mul_le_mul_right b (by positivity)
  intro x t a g
  exact h.2 x t (by rw [suma,suma j k n,g,a]) (by rw [sumar,sumar j k n,g])

theorem desempata (l : n≤B) (h : Caja B d n) : Menor d n := by
  intro x a v
  by_cases b : x≤B
  · exact h.2 x b a v
  omega

end CodexBAvocetasUnConcursoEnUnIntervaloFinito
#print axioms CodexBAvocetasUnConcursoEnUnIntervaloFinito.reduce
#print axioms CodexBAvocetasUnConcursoEnUnIntervaloFinito.inicio
#print axioms CodexBAvocetasUnConcursoEnUnIntervaloFinito.desempata
