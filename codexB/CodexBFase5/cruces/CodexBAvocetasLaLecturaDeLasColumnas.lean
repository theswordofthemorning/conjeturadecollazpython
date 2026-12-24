import CodexBAvocetasUnSoloPrefijoDeLongitudAcotada

/- Codex B · R1198 · Avocetas. Lectura de d bits con ceros iniciales desde el dígito más significativo y una misma transición en cada paso. -/
namespace CodexBAvocetasLaLecturaDeLasColumnas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas existen)
open CodexBAvocetasQueParidadPermiteLaLlegada (tres)
open CodexBAvocetasTrasladarLaParejaAlta (Alta baja)
open CodexBAvocetasTransportarLosCuatroRelojes (traslada)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasParejas (Empareja falla)
open CodexBAvocetasLaParteBajaDeUnSoloTablero (forma)
open CodexBAvocetasDecision (encuentro)
open CodexBAvocetasUnaParejaEnLugarDeDos (Superior reloj)
open IgualdadIdentitaria (Identicos Collatz)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnBloqueAlineadoEnCadaAltura (Lleno dentro alineado)
open CodexBAvocetasEnCadaPrefijoHayExcepciones (Juntas acotado)
open CodexBUnSoloColorQueSeProlongue (todos)
open CodexBAvocetasTrasladarLaParejaAlta (columna)
open CodexBAvocetasUnSoloPrefijoDeLongitudAcotada (Bloque ninguno)

structure Lector (N : ℕ) where
  inicio : Fin N
  paso : Fin N → ℕ → Fin N
  acepta : Fin N → Bool

variable (A₀ : Lector N)
def lee (x : Fin N) : ℕ → ℕ → Fin N
| 0,_ => x
| k+1,i => A₀.paso (lee x k (i/2)) (i%2)

def Pasa (d i : ℕ) := A₀.acepta (lee A₀ A₀.inicio d i)=true

theorem ultimo (x : Fin N) (h : b<2) (k i : ℕ) :
    lee A₀ x (k+1) (i*2+b)=A₀.paso (lee A₀ x k i) b := by
  rw [lee,show (i*2+b)/2=i by omega,show (i*2+b)%2=b by omega]

theorem junta (x : Fin N) (r u : ℕ) (h : j<2^k) :
    lee A₀ x (r+k) (u*2^k+j)=lee A₀ (lee A₀ x r u) k j := by
  induction k generalizing j with
  | zero =>
    simp only [show j=0 by simpa using h,pow_zero,mul_one,add_zero,lee]
  | succ k ih =>
    rw [pow_succ] at h ⊢
    rw [←add_assoc,←mul_assoc]
    simp only [lee]
    rw [
      show (u*2^k*2+j)/2=u*2^k+j/2 by omega,show (u*2^k*2+j)%2=j%2 by omega,
      ih (by omega)]

theorem primero (x : Fin N) (h : b<2) (v : j<2^k) :
    lee A₀ x (k+1) (b*2^k+j)=lee A₀ (A₀.paso x b) k j := by
  rw [add_comm k 1,junta A₀ x 1 b v]
  rw [lee,lee,Nat.mod_eq_of_lt h]

end CodexBAvocetasLaLecturaDeLasColumnas
#print axioms CodexBAvocetasLaLecturaDeLasColumnas.ultimo
#print axioms CodexBAvocetasLaLecturaDeLasColumnas.junta
#print axioms CodexBAvocetasLaLecturaDeLasColumnas.primero
