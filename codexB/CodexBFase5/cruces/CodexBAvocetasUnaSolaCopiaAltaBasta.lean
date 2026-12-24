import CodexBAvocetasElPesoAbsorbidoPorLaDiferencia

/- Codex B · R1374 · Avocetas. Con la separación entera, vencer en cualquier copia positiva ya obliga a ser el índice elegido. -/
namespace CodexBAvocetasUnaSolaCopiaAltaBasta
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

theorem compara (g : Brecha d) (a : 2^d≤n) (h : Vence d n)
    (l : k≤d) (e : iterar k x=iterar d n) (u : peso k x≤peso d n) :
    2^d*3^peso k x≤2^k*3^peso d n := by
  have v := igual_salida h (Nat.lt_two_pow_self.le.trans a) l e u
  let c := 2^k*3^(peso d n-peso k x)
  have t : 2^d≤c := by
    by_contra! b
    have r := salto g l u (pocos k x) b
    change 2^d*n≤c*(n+peso d n) at v
    change c+peso d n≤2^d at r
    rcases Nat.eq_zero_or_pos (peso d n) with z|z
    · rw [z,add_zero] at v
      exact b.not_ge (Nat.le_of_mul_le_mul_right v
        (lt_of_lt_of_le (by positivity : 0<2^d) a))
    have j := (Nat.mul_le_mul_right n r).trans v
    rw [add_mul,mul_add,mul_comm (peso d n)] at j
    have f := Nat.mul_lt_mul_of_pos_right (b.trans_le a) z
    omega
  unfold c at t
  have b := Nat.mul_le_mul_right (3^peso k x) t
  rwa [mul_assoc,←pow_add,Nat.sub_add_cancel u] at b

theorem necesaria (g : Brecha d) (f : Firma d i w y) (p : 0<b)
    (v : Vence d (i+2^d*b)) : Record d w y := by
  have a : 2^d≤ i+2^d*b :=
    (Nat.le_mul_of_pos_right _ p).trans (Nat.le_add_left ..)
  have s := (alzar d i b).2.trans f.cuenta
  apply gana f
  apply (CodexBAvocetasElMaximoDeLasAlturasTernarias.umbral ..).mpr
  intro u l
  have t := (cota f l).2
  have r : altura y u≤d := by omega
  obtain ⟨j,o⟩ := (origen f l _).mpr le_rfl
  rw [←(partes l y b).1] at o
  obtain ⟨e,q⟩ := sube o
  have k := compara g a v r (e.trans (baja f b).symm) (by rw [s,q];exact l)
  rw [s,q] at k
  exact (producto r).mpr k

theorem todas_iguales (g : Brecha d) (a : i<2^d) (p : 0<b) :
    Vence d (i+2^d*b) ↔ Elegida d i := by
  refine ⟨fun h=>?_,fun h=>todas a h b p⟩
  have f : Firma d i (peso d i) (iterar d i) := ⟨a,rfl,rfl⟩
  exact ⟨(principal f).mpr (necesaria g f p h),abajo (copia_menor h)⟩

end CodexBAvocetasUnaSolaCopiaAltaBasta
#print axioms CodexBAvocetasUnaSolaCopiaAltaBasta.compara
#print axioms CodexBAvocetasUnaSolaCopiaAltaBasta.necesaria
#print axioms CodexBAvocetasUnaSolaCopiaAltaBasta.todas_iguales
