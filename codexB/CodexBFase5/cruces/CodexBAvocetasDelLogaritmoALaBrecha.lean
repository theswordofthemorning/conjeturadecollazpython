import CodexBAvocetasLaHipotesisDeRhinParaElCorte

/- Codex B · R1372 · Avocetas. La desigualdad de Rhin sólo se necesita a partir de 128 para la separación entera. -/
namespace CodexBAvocetasDelLogaritmoALaBrecha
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

theorem factor (v : 128≤m) : (m+1)^15≤2*m^15 := by
  have h := Nat.pow_le_pow_left (by omega : 128*(m+1)≤129*m) 15
  rw [mul_pow,mul_pow] at h
  have b : 129^15≤128^15*2 := by decide
  have t := h.trans (Nat.mul_le_mul_right _ b)
  rw [mul_assoc] at t
  exact Nat.le_of_mul_le_mul_left t (by positivity)

theorem grande (v : 128≤m) : 2*m^15≤2^m := by
  induction m, v using Nat.le_induction with
  | base => decide
  | succ m l ih =>
    rw [pow_succ' 2 m]
    exact Nat.mul_le_mul_left _ ((factor l).trans ih)

theorem cola (h : Rhin) (l : 128≤m) (a : 3^r<2^m) :
    3^r+r≤2^m := by
  have b : r<m := by
    by_contra! t
    have c := (Nat.pow_le_pow_left (by decide : 2≤3) m).trans
      (Nat.pow_le_pow_right (by decide) t)
    omega
  have g := entera h l a
  have t := grande l
  have c : m≤m^15 := by simpa using Nat.pow_le_pow_right (show 0<m by omega) (by decide : 1≤15)
  by_contra! u
  have v := Nat.mul_le_mul_right (m^14) (by omega : 2^m-3^r≤m)
  rw [←pow_succ',show 14+1=15 by rfl] at v
  omega

theorem brecha (h : Rhin) (d : ℕ) : Brecha d := by
  intro m _ r v
  by_cases l : m≤127
  · exact finita m l r v
  exact cola h (by omega) v

end CodexBAvocetasDelLogaritmoALaBrecha
#print axioms CodexBAvocetasDelLogaritmoALaBrecha.factor
#print axioms CodexBAvocetasDelLogaritmoALaBrecha.grande
#print axioms CodexBAvocetasDelLogaritmoALaBrecha.cola
#print axioms CodexBAvocetasDelLogaritmoALaBrecha.brecha
