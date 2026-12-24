import CodexBNoSePuedeRepetirUnBloqueEntero

/- Codex B · R393. El instante exacto de la primera letra distinta se transporta para cualquier pareja. En la fase u hay que descontar u posiciones. -/
namespace CodexBAmpliarTodosLosRelojes
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaFaseDeLaCopia (copia Marca fase)
open CodexBCadaBloqueLeeUnaLetra (baja sube divide)
open CodexBAmpliarTodasLasPrimerasParejas (PrimeraEn texto multiplica exacta)
open CodexBPrimerAnchoSinRepetidos (Separa)
open CodexBUnaSolaParejaAdelanta (existe)
open CodexBElInicioDeCadaCambio (Cambio aparece cambia unica exactamente)
open CodexBElZoomHastaCualquierCorte (Dibuja escala viaje limpia cambios)
open CodexBEscribirTodosLosBits (alzada Escribe solo_uno)
open CodexBCopiaSimultanea (D alza)
open CodexBRamificacionDeUnaFecha (conserva)
open CodexBDosBloquesDeParidad (criterio)
open CodexBAmpliacionEnCadaSubfamilia (cabecera marca rama prefijo)
open CodexBCuatroEnUnaFranjaDeCambios (franja)
open CodexBCadaBloqueLeeUnaLetra (coloca fin)
open CodexBVisita (paso)
open CodexBPrecioInverso (primer)
open CodexBCopiasEnProgresion (positivo)
open CodexBLaParteFijaDelBloque (Plano medio pares impares cota)
open CodexBSubirOBajarConElMismoDibujo (cae trepa)
open CodexBLaUltimaAlarmaAparente (tope ultima reloj)
open CodexBNoSePuedeRepetirUnBloqueEntero (aparente techo distinto)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 2500000

def Rompe (s : ℕ → ℕ) (i j m : ℕ) :=
  Igual s i j m ∧ s (i+m)≠s (j+m)

theorem valora (h : iterar i x≠iterar j x) :
    Igual (bits x) i j m ↔ m≤valor x (i,j) := by
  rw [paridad,CodexBCongruenciaDeTramos.distancia,Nat.pow_dvd_iff_le_padicValNat
    (by decide) (Nat.dist_pos_of_ne h).ne']
  rfl

theorem corta : Rompe (bits x) i j m ↔ iterar i x≠iterar j x ∧ valor x (i,j)=m := by
  constructor
  · rintro ⟨h,e⟩
    have t : ¬Igual (bits x) i j (m+1) := fun u=>e (u _ (Nat.lt_succ_self _))
    have r : iterar i x≠iterar j x := fun w=>t (paridad.mpr (by rw [w]))
    have u := (valora r).mp h
    have v := mt (valora r).mpr t
    exact ⟨r,by omega⟩
  rintro ⟨a,b⟩
  have h := (valora a).mpr b.ge
  refine ⟨h,fun t=>?_⟩
  have v := (valora a).mp (paridad.mpr ((nueva (paridad.mp h)).mpr t))
  omega

theorem ultima_letra (p : 0<L) (c s : ℕ → ℕ) (i m : ℕ) :
    copia L c s (i*L+((m+1)*L-1))=s (i+m) := by
  rw [show i*L+((m+1)*L-1)=(i+m)*L+(L-1) by rw [add_mul i,Nat.succ_mul m L];omega]
  exact fin p _ _ _

theorem copia_completa (p : 0<L) (e : Rompe s i j m) (c : ℕ → ℕ) :
    Rompe (copia L c s) (i*L) (j*L) ((m+1)*L-1) := by
  have y : ((m+1)*L-1)/L=m := by
    have a := (Nat.le_div_iff_mul_le p).mpr
      (by rw [Nat.succ_mul m L];omega : m*L≤(m+1)*L-1)
    have b := (Nat.div_lt_iff_lt_mul p).mpr
      (by rw [Nat.succ_mul m L];omega : (m+1)*L-1<(m+1)*L)
    omega
  refine ⟨sube p (by rw [y];exact e.1),?_⟩
  rw [ultima_letra p,ultima_letra p]
  exact e.2

theorem adelanta (e : Rompe s i j m) (v : u≤m) :
    Rompe s (i+u) (j+u) (m-u) := by
  refine ⟨CodexBPrimerasPosicionesDeUnTexto.mueve e.1 (by omega),?_⟩
  rw [add_assoc,add_assoc,Nat.add_sub_of_le v]
  exact e.2

theorem exacta_fase (p : 0<L) (g : Dibuja x L H c s) (e : Rompe s i j m) (r : i≤j)
    (l : (j+m+1)*L≤2*H) (v : u<L) :
    iterar (i*L+u) x≠iterar (j*L+u) x ∧
    valor x (i*L+u,j*L+u)+u+1=(m+1)*L := by
  have z : L≤(m+1)*L := Nat.le_mul_of_pos_left _ (by omega)
  have t := copia_completa p e c
  have b := adelanta t (by omega : u≤(m+1)*L-1)
  have y := Nat.mul_le_mul_right L r
  rw [show j+m+1=j+(m+1) by omega,add_mul j] at l
  have a : Rompe (bits x) (i*L+u) (j*L+u) ((m+1)*L-1-u) := by
    refine ⟨fun n h=>?_,?_⟩
    · rw [g _ (by omega),g _ (by omega)];exact b.1 n h
    rw [g _ (by omega),g _ (by omega)];exact b.2
  obtain ⟨f,k⟩ := corta.mp a
  exact ⟨f,by omega⟩

end CodexBAmpliarTodosLosRelojes
#print axioms CodexBAmpliarTodosLosRelojes.valora
#print axioms CodexBAmpliarTodosLosRelojes.corta
#print axioms CodexBAmpliarTodosLosRelojes.ultima_letra
#print axioms CodexBAmpliarTodosLosRelojes.copia_completa
#print axioms CodexBAmpliarTodosLosRelojes.adelanta
#print axioms CodexBAmpliarTodosLosRelojes.exacta_fase
