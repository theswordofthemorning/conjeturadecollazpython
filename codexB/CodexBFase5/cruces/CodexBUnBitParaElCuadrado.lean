import CodexBElUmbralDeUnBit
import CodexBAlturaSegunLasCifras

/- Codex B · R333. Regla efectiva para todos los anchos. Basta comparar el dibujo y el tipo final de cada posición. -/
namespace CodexBUnBitParaElCuadrado
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBOchoFilas (origen concreta impares)
open CodexBPalabrasDeCincoLetras (pasos avanza)
open CodexBUltimoTipoSuficiente (Filas exacta relojes)
open Salidas (iterar sumar T)
open Reinicios (peso)
open CodexBLaParidadQueFaltaba (bit tipo8 clasico congruencia recupera)
open CodexBCincoLetras (de_sitio)
open CodexBElPrimerSitioDeTiempoMinimo (minimo coef cumple primero)
open CodexBElUmbralDeUnBit (VeTodo techo altura exacto separa limites)
open CodexBAlturaSegunLasCifras (libre)
open CodexBCuantasCifrasPuedenSubir (cota)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z n k i j w H r L P : ℕ}
set_option maxHeartbeats 1750000

set_option exponentiation.threshold 5000

def Basta (w n k : ℕ) := 3^n*2^w<2^n*techo k

theorem altura_local (p : Sitio x) (l : x<2^w) (a : i≤n) (s : Basta w n k) :
    U^[i] x+1<techo k := by
  apply (Nat.mul_lt_mul_left (Nat.two_pow_pos n)).mp
  exact ((libre p ((cota x i).trans a)).trans
    (Nat.mul_le_mul_left _ (show x+1≤2^w from l))).trans_lt s

theorem triangula (p : Sitio x) (q : Sitio y) (l : x<2^w) (r : y<2^w)
    (a : i≤n) (b : j≤n) (s : Basta w n k) :
    (Igual (U^[i] x) (U^[j] y) k ∧
      U^[i+k] x%9=U^[j+k] y%9) ↔ U^[i] x=U^[j] y := by
  rw [add_comm i,add_comm j,Function.iterate_add_apply,Function.iterate_add_apply]
  constructor
  · rintro ⟨h,f⟩
    have u := altura_local p l a s
    have v := altura_local q r b s
    have c := mantiene p i
    have d := mantiene q j
    exact (altura (H:=techo k-1) (k:=k)).mpr (by omega)
      _ (by omega) _ (by omega) c d h ((recupera c d h).mpr f)
  intro h
  rw [h]
  exact ⟨fun _ _=>rfl,rfl⟩

theorem lineal (t : 306*w+179*n≤306*(k+3)) : Basta w n k := by
  have a : 3^n*2^w≤2^n*2^(k+3) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 306≠0)).mp
    rw [mul_pow,mul_pow,←pow_mul 3,←pow_mul,←pow_mul,←pow_mul]
    have f : 3^(n*306)≤2^(485*n) := by
      rw [Nat.mul_comm n,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide +kernel : 3^306≤2^485) _
    apply le_trans (Nat.mul_le_mul_right _ f)
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have t := Nat.two_pow_pos k
  have h := limites k
  exact a.trans_lt (Nat.mul_lt_mul_of_pos_left (by rw [pow_add];omega) (Nat.two_pow_pos n))

theorem crece (g : Basta w k k) : Basta w (k+1) (k+1) := by
  unfold Basta at *
  have a : 3*techo k≤2*techo (k+1) := by
    have h := limites k
    have u := limites (k+1)
    rw [pow_succ] at u
    omega
  rw [pow_succ',mul_assoc,pow_succ,mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left g (by decide : 0<3)).trans_le
    (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ a)

theorem siempre (g : Basta w k k) (l : k≤n) : Basta w n n := by
  induction n, l using Nat.le_induction with
  | base => exact g
  | succ n _ ih => exact crece ih

end CodexBUnBitParaElCuadrado
#print axioms CodexBUnBitParaElCuadrado.altura_local
#print axioms CodexBUnBitParaElCuadrado.triangula
#print axioms CodexBUnBitParaElCuadrado.lineal
#print axioms CodexBUnBitParaElCuadrado.crece
#print axioms CodexBUnBitParaElCuadrado.siempre
