import CodexBTodosSeReunenPeroNingunoEnElPlazo

/- Codex B · R595. Una reunión encierra la razón de los viajeros entre dos límites que sólo usan los pasos y los pesos. -/
namespace CodexBLaDesigualdadDeDosRecorridos
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBIdentidad (shortcut)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBElMargenQueSeMantieneAlDuplicar (Cerca)
open CodexBTodaEntradaAUnaEsUnaUveReal (genuina)
open CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala (Viva)
open CodexBElSaldoDeImparesAlLlegarAUno (altura saldo traza cruce)
open CodexBUnaFranjaEnteraBajoCadaEscalaDelRecord (Franja)
open CodexBNingunPlazoBastaParaEsasFusiones (Limite arbitrarias sincrona)
open CodexBLaObstruccionAlcanzaCualquierRadioFijo (borde centro)
open CodexBLaProgresionNoPuedeAcompanarAlRecord (pendientes)
open CodexBElRecorridoConservaElCociente (division)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem intervalo (x d : ℕ) :
    3^peso d x*x≤2^d*iterar d x ∧ 2^d*iterar d x<3^peso d x*(x+2^d) := by
  have u := Nat.mod_lt (iterar d x) (by positivity : 0<3^peso d x)
  have v := Nat.mod_add_div (iterar d x) (3^peso d x)
  rw [(division x d).1] at v
  have b : iterar d x<3^peso d x*(x/2^d+1) := by rw [Nat.mul_succ];omega
  refine ⟨by rw [CodexBRepartoDirecto.entera];omega,?_⟩
  apply (Nat.mul_lt_mul_of_pos_left b (by positivity : 0<2^d)).trans_le
  rw [mul_left_comm,Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_div_le _ _) _)

def Cotas (A B x y u v : ℕ) := A*x<B*(y+v) ∧ B*y<A*(x+u)

theorem juntos (e : iterar d x = iterar k y) :
    Cotas (2^k*3^peso d x) (2^d*3^peso k y) x y (2^d) (2^k) := by
  obtain ⟨l,r⟩ := intervalo x d
  obtain ⟨h,t⟩ := intervalo y k
  rw [e] at l r
  unfold Cotas
  simp only [mul_assoc]
  constructor
  · apply (Nat.mul_le_mul_left (2^k) l).trans_lt
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left t (by positivity)
  apply (Nat.mul_le_mul_left (2^d) h).trans_lt
  rw [mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left r (by positivity)

def razon (k a d b : ℕ) := 2^(k-d)*3^(a-b)

theorem factor (k a d b : ℕ) :
    2^k*3^a=(2^min k d*3^min a b)*razon k a d b := by
  unfold razon
  rw [show k-d=k-min k d by omega,show a-b=a-min a b by omega]
  symm
  calc
    _ = (2^(k-min k d)*2^min k d)*(3^(a-min a b)*3^min a b) := by ring
    _ = _ := by rw [Nat.pow_sub_mul_pow _ (min_le_left _ _),Nat.pow_sub_mul_pow _ (min_le_left _ _)]

theorem reduce (e : iterar d x = iterar k y) :
    Cotas (razon k (peso d x) d (peso k y)) (razon d (peso k y) k (peso d x)) x y (2^d) (2^k) := by
  have g := juntos e
  rw [factor k _ d (peso k y),factor d _ k (peso d x),min_comm d k,
    min_comm (peso k y) (peso d x)] at g
  unfold Cotas at *
  simp only [mul_assoc (2^min k d*3^min (peso d x) (peso k y))] at g
  exact ⟨Nat.lt_of_mul_lt_mul_left g.1,Nat.lt_of_mul_lt_mul_left g.2⟩

end CodexBLaDesigualdadDeDosRecorridos
#print axioms CodexBLaDesigualdadDeDosRecorridos.intervalo
#print axioms CodexBLaDesigualdadDeDosRecorridos.juntos
#print axioms CodexBLaDesigualdadDeDosRecorridos.factor
#print axioms CodexBLaDesigualdadDeDosRecorridos.reduce
