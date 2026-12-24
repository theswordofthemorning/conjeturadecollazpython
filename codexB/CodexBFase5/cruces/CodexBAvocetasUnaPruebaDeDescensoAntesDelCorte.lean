import CodexBAvocetasUnaBusquedaPolinomicaEnLaAltura

/- Codex B · R1398 · Avocetas. Una verificación de descensos individuales basta para resolver la base de las franjas. -/
namespace CodexBAvocetasUnaPruebaDeDescensoAntesDelCorte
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
open CodexBAvocetasCuandoElRecordBastaParaElIntervalo (necesaria)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo transfiere pareja)
open IgualdadIdentitaria (Identicos LlegaA1 llega_a_1_iff Collatz identicos_refl)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope valida crece)
open CodexBAvocetasUnIntervaloDeReunionesConUnMenor (borde inicial monotona cubre extiende)
open CodexBAvocetasLosVecinosDeLaFranjaDelMinimo (Pregunta Piso)
open CodexBAvocetasUnaListaEntreBordesAritmeticos (prefijo global)
open CodexBAvocetasCuandoElPrimerIndiceSuperaElBorde (vacia finito)

def baja (n : ℕ) : ℕ → ℕ → Bool
| 0,y => decide (y<n)
| k+1,y => decide (y<n) || baja n k (T y)

theorem lectura (a : baja n d y=true) : ∃k≤d, iterar k y<n := by
  induction d generalizing y with
  | zero =>
    simp only [baja,decide_eq_true_eq] at a
    exact ⟨0,le_rfl,by rwa [iterar]⟩
  | succ d ih =>
    simp only [baja,Bool.or_eq_true,decide_eq_true_eq] at a
    rcases a with b|b
    · exact ⟨0,Nat.zero_le _,by rwa [iterar]⟩
    obtain ⟨k,l,v⟩ := ih b
    exact ⟨k+1,by omega,by rwa [iterar]⟩

def comprueba (D K : ℕ) :=
  (List.range D).all fun i=>baja (i+2) K (i+2)

theorem resuelve (h : comprueba D K=true) : Intervalo (D+2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p l
    by_cases a : n=1
    · exact (llega_a_1_iff n).mpr (by rw [a];exact identicos_refl 1)
    have g := List.all_eq_true.mp h (n-2) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel (by omega : 2≤n)] at g
    obtain ⟨k,t,b⟩ := lectura g
    by_contra v
    have z := necesaria p v (fun y r s=>ih y r s (r.trans l)) K
    exact b.not_ge (no_baja z t)

end CodexBAvocetasUnaPruebaDeDescensoAntesDelCorte
#print axioms CodexBAvocetasUnaPruebaDeDescensoAntesDelCorte.lectura
#print axioms CodexBAvocetasUnaPruebaDeDescensoAntesDelCorte.resuelve
