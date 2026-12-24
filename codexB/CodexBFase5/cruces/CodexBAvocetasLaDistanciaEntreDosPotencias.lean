import CodexBAvocetasLaMesetaQueDariaUnaFuga

/- Codex B · R1370 · Avocetas. Una hipótesis entera de separación se comprueba sin hipótesis externas hasta la altura 127. -/
namespace CodexBAvocetasLaDistanciaEntreDosPotencias
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLosDosCocientesDeUnaVisita (sube corta)
open CodexBAvocetasLosCocientesDeLasCuatroRamas (partes)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (pico nivel alcanza)
open CodexBAvocetasElResponsableTambienEsPregunta (Record)
open CodexBAvocetasGanarPorLaPendiente (Domina gana producto)
open CodexBAvocetasElMismoRecordEnTodasLasCopias (principal)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida Menor abajo test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda arbol caracteriza)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence todas no_baja copia_menor)
open CodexBAvocetasElErrorDeUnaEntradaSinSocioMenor (acota)
open CodexBAvocetasElSaltoEnteroEntreDosPendientes (igual_salida)
open CodexBAvocetasLaFilaDeUnRecord (Intervalo transfiere pareja copia visita)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBIdentidad (shortcut)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

def Brecha (d : ℕ) := ∀m≤d, ∀r, 3^r<2^m → 3^r+r≤2^m

def comprueba (m : ℕ) : Bool :=
  let r := Nat.log 3 (2^m-1)
  decide (3^r+r≤2^m)

theorem suficiente (h : comprueba m=true) (l : 3^r<2^m) : 3^r+r≤2^m := by
  simp only [comprueba,decide_eq_true_eq] at h
  have b := Nat.le_log_of_pow_le (by decide : 1<3) (by omega : 3^r≤2^m-1)
  exact (Nat.add_le_add (Nat.pow_le_pow_right (by decide) b) b).trans h

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
theorem tabla : (List.range 128).all comprueba=true := by decide

theorem finita : Brecha 127 := by
  intro m l r v
  exact suficiente (List.all_eq_true.mp tabla m (List.mem_range.mpr (by omega))) v

end CodexBAvocetasLaDistanciaEntreDosPotencias
#print axioms CodexBAvocetasLaDistanciaEntreDosPotencias.suficiente
#print axioms CodexBAvocetasLaDistanciaEntreDosPotencias.tabla
#print axioms CodexBAvocetasLaDistanciaEntreDosPotencias.finita
