import CodexBAvocetasDelLogaritmoALaBrecha

/- Codex B · R1373 · Avocetas. Al cambiar de peso se gana en el coeficiente alto al menos el peso completo. -/
namespace CodexBAvocetasElPesoAbsorbidoPorLaDiferencia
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
open CodexBAvocetasLaDistanciaEntreDosPotencias (Brecha finita)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin entera)

theorem salto (g : Brecha d) (l : k≤d) (a : u≤w) (b : u≤k)
    (t : 2^k*3^(w-u)<2^d) :
    2^k*3^(w-u)+w≤2^d := by
  have h : 2^d=2^k*2^(d-k) := by rw [←pow_add,Nat.add_sub_of_le l]
  rw [h] at t ⊢
  have v := Nat.lt_of_mul_lt_mul_left t
  have e := g (d-k) (by omega) (w-u) v
  have p : k+1≤2^k := Nat.lt_two_pow_self
  have c := Nat.mul_le_mul_right (2^(d-k)-3^(w-u)) p
  have r := Nat.mul_le_mul_left k (by omega : 1≤2^(d-k)-3^(w-u))
  rw [Nat.add_mul,one_mul,Nat.mul_sub (2^k)] at c
  rw [Nat.mul_one] at r
  omega

end CodexBAvocetasElPesoAbsorbidoPorLaDiferencia
#print axioms CodexBAvocetasElPesoAbsorbidoPorLaDiferencia.salto
