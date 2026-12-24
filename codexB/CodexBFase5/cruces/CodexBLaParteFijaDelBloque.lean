import CodexBAmpliacionEnCadaSubfamilia
import CodexBElPesoDeUnaSerie

/- Codex B · R390. En cada bloque de la ampliación se conoce una larga zona constante. Si es par se paga en altura de origen. Si es impar se paga en altura de llegada. -/
namespace CodexBLaParteFijaDelBloque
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 2250000

def Plano (x L d v : ℕ) := ∀ t, d+1≤t → t<L-1 → bits x t=v

theorem medio (p : 2*d+4≤L) (g : Dibuja x L H (cabecera a d u) s)
    (y : (k+1)*L≤2*H) : Plano (iterar (k*L) x) L d (1-u) := by
  have l : 0<L := by omega
  intro t e w
  have b : bits (iterar (k*L) x) t=bits x (k*L+t) := by unfold bits;rw [sumar]
  rw [b,g _ (by rw [Nat.succ_mul] at y;omega),coloca l,Nat.mod_eq_of_lt (by omega : t<L),
    ite_eq_right (by omega : t≠L-1),cabecera,ite_eq_right (by omega : ¬t<d),
    ite_eq_right (by omega : t≠d)]

theorem pares (p : 2*d+4≤L) (g : Plano x L d 0) :
    iterar (d+1) x=2^(L-d-2)*iterar (L-1) x := by
  have t := CodexBElPesoDeUnaSerie.liso (by omega : d+1≤L-1) g
  simp only [mul_zero,add_zero] at t
  have e : d+1+(L-d-2)=L-1 := by omega
  rw [←e,Cota.sumaPeso] at t
  have u : peso (L-d-2) (iterar (d+1) x)=0 := by omega
  rw [←e,sumar (d+1) (L-d-2)]
  exact (CodexBTrazo.nulo _).mp ⟨rfl,u⟩

theorem impares (p : 2*d+4≤L) (g : Plano x L d 1) : L-d-2≤peso L x := by
  have t := CodexBElPesoDeUnaSerie.liso (by omega : d+1≤L-1) g
  have v := CodexBElPesoDeUnaSerie.paso x (L-1)
  rw [Nat.sub_add_cancel (by omega : 1≤L)] at v
  simp only [mul_one] at t
  omega

theorem termina (p : 0<L) (x : ℕ) : iterar L x≤2*iterar (L-1) x := by
  have e := paso x (L-1)
  rw [Nat.sub_add_cancel p] at e
  rw [e,T]
  split <;> omega

theorem cota (p : 2*d+4≤L) (z : 0<x) (g : Plano x L d 0) :
    2^L*iterar L x≤(8*3^(d+1))*x := by
  have c := primer (rfl : iterar (d+1) x = iterar (d+1) x) (CodexBTrazo.cota _ _)
  have r := pares p g
  have w : (2:ℕ)^L=2^(d+1)*2^(L-d-2)*2 := by rw [←pow_add,←pow_succ];congr 1;omega
  calc
    _ ≤ 2^L*(2*iterar (L-1) x) := Nat.mul_le_mul_left _ (termina (by omega) _)
    _ = 4*(2^(d+1)*iterar (d+1) x) := by rw [w,r];ring
    _ ≤ 4*(2^(d+1)*(iterar (d+1) x+1)) := by gcongr;omega
    _ ≤ 4*(3^(d+1)*(x+1)) := Nat.mul_le_mul_left _ c
    _ ≤ 4*(3^(d+1)*(2*x)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

end CodexBLaParteFijaDelBloque
#print axioms CodexBLaParteFijaDelBloque.medio
#print axioms CodexBLaParteFijaDelBloque.pares
#print axioms CodexBLaParteFijaDelBloque.impares
#print axioms CodexBLaParteFijaDelBloque.termina
#print axioms CodexBLaParteFijaDelBloque.cota
