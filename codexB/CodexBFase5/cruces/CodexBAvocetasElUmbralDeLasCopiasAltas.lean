import CodexBAvocetasElSaltoEnteroEntreDosPendientes

/- Codex B · R1341 · Avocetas. Para b positivo al menos igual al peso, se decide de una vez la minimalidad de toda la progresión. -/
namespace CodexBAvocetasElUmbralDeLasCopiasAltas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite ancho)
open CodexBAvocetasTrasladarLaParejaAlta (baja)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva estreno)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaVentanaDeLasCopias (valor)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasLosDosCocientesDeUnaVisita (inversa sube divide corta)
open CodexBAvocetasElPesoDeUnAntecesorInterior (tope)
open CodexBAvocetasLosCocientesDeLasCuatroRamas (partes)
open CodexBAvocetasLaPrimeraAlturaDeCadaResto (altura origen inicio)
open CodexBAvocetasElPrecioDeCadaPesoMenor (cota)
open CodexBAvocetasElMaximoDeLasAlturasTernarias (nivel pico domina umbral extremos)
open CodexBAvocetasElMaximoEnLaAlturaDelResto (estreno_resto)
open CodexBAvocetasElResponsableTambienEsPregunta (Record)
open CodexBAvocetasUnMaximoSinEmpates (unidad no_iguales)
open CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos (piso)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasGanarPorLaPendiente (Domina gana producto nivel_bajo)
open CodexBAvocetasElMismoRecordEnTodasLasCopias (favorece obliga criterio principal baja_indice)
open CodexBAvocetasTodoPrefijoDeUnRecord (antes prefijo firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida abajo arriba modulo test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda raiz arbol caracteriza)
open CodexBAvocetasLaVentajaDeUnPesoMenor (pierde)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence todas precede no_baja copia_menor)
open CodexBAvocetasElErrorDeUnaEntradaSinSocioMenor (corto acota)
open CodexBAvocetasElSaltoEnteroEntreDosPendientes (domina_peso)

theorem alta (f : Firma d i w y) (h : Vence d (i+2^d*b)) (p : 0<b) (a : w≤b) :
    Record d w y := by
  have l : 2^d≤ i+2^d*b :=
    (Nat.le_mul_of_pos_right _ p).trans (Nat.le_add_left ..)
  have v : 0< i+2^d*b := lt_of_lt_of_le (by positivity) l
  have c : d≤ i+2^d*b := (Nat.lt_two_pow_self (n:=d)).le.trans l
  have s : peso d (i+2^d*b)=w := (alzar d i b).2.trans f.cuenta
  have t : peso d (i+2^d*b)*2^d≤ i+2^d*b := by
    rw [s,mul_comm]
    exact (Nat.mul_le_mul_left _ a).trans (Nat.le_add_left ..)
  apply gana f
  apply (umbral ..).mpr
  intro u m
  have g := (cota f m).2
  have r : altura y u≤d := by omega
  obtain ⟨j,o⟩ := (origen f m _).mpr le_rfl
  rw [←(partes m y b).1] at o
  obtain ⟨e,q⟩ := sube o
  have k := domina_peso h v c t r (e.trans (baja f b).symm) (by rw [s,q]; exact m)
  rw [s,q] at k
  exact (producto r).mpr k

theorem necesaria (l : i<2^d) (p : 0<b) (a : peso d i≤b) (h : Vence d (i+2^d*b)) :
    Elegida d i := by
  have f : Firma d i (peso d i) (iterar d i) := ⟨l,rfl,rfl⟩
  exact ⟨(principal f).mpr (alta f h p a),abajo (copia_menor h)⟩

theorem estable (l : i<2^d) (p : 0<b) (a : peso d i≤b) :
    Vence d (i+2^d*b) ↔ Elegida d i :=
  ⟨necesaria l p a,fun h=>todas l h _ p⟩

theorem todas_o_no (l : i<2^d) :
    Elegida d i ↔ ∀b>0, Vence d (i+2^d*b) :=
  ⟨todas l,fun h=>necesaria l (by omega : 0<peso d i+1)
    (Nat.le_succ _) (h _ (by omega))⟩

end CodexBAvocetasElUmbralDeLasCopiasAltas
#print axioms CodexBAvocetasElUmbralDeLasCopiasAltas.alta
#print axioms CodexBAvocetasElUmbralDeLasCopiasAltas.necesaria
#print axioms CodexBAvocetasElUmbralDeLasCopiasAltas.estable
#print axioms CodexBAvocetasElUmbralDeLasCopiasAltas.todas_o_no
