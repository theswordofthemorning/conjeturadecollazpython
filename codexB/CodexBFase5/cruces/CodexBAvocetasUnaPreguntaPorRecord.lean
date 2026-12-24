import CodexBAvocetasUnaSolaCopiaAltaBasta

/- Codex B · R1375 · Avocetas. Al usar las ramas cero y uno, una sola pregunta por récord cubre la franja binaria bajo la brecha. -/
namespace CodexBAvocetasUnaPreguntaPorRecord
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
open CodexBAvocetasDelLogaritmoALaBrecha (brecha)
open CodexBAvocetasElPesoAbsorbidoPorLaDiferencia (salto)
open CodexBAvocetasUnaSolaCopiaAltaBasta (todas_iguales)

def Unica (d : ℕ) := ∀w y, 0<w → Record d w y → Identicos (y+3^w) y

theorem pregunta (f : Firma d i w y) :
    Identicos (y+3^w) y ↔ Identicos (i+2^d) i := by
  have h := copia f 1
  have t := copia f 0
  rw [mul_one,mul_one] at h
  rw [mul_zero,mul_zero,add_zero,add_zero] at t
  exact ⟨fun v=>identicos_trans h (identicos_trans v (identicos_symm t)),
    fun v=>identicos_trans (identicos_symm h) (identicos_trans v t)⟩

theorem exige (h : Intervalo (2^(d+1))) : Unica d := by
  intro w y l r
  obtain ⟨i,f⟩ := r.1.1
  have b := f.bajo
  have p := CodexBAvocetasLasFirmasNuevasQueResisten.positiva f l
  apply (pregunta f).mpr
  rw [pow_succ] at h
  exact pareja (h _ (by positivity) (by omega)) (h _ p (by omega))

theorem peso_positivo (_a : i<2^d) (p : 0<d) (e : Elegida d i) : 0<peso d i := by
  have v := CodexBAvocetasTodoPrefijoDeUnRecord.firme e.1 d le_rfl
  by_contra! b
  rw [show peso d i=0 by omega,pow_zero] at v
  have l := Nat.lt_two_pow_self (n:=d)
  omega

end CodexBAvocetasUnaPreguntaPorRecord
#print axioms CodexBAvocetasUnaPreguntaPorRecord.pregunta
#print axioms CodexBAvocetasUnaPreguntaPorRecord.exige
#print axioms CodexBAvocetasUnaPreguntaPorRecord.peso_positivo
