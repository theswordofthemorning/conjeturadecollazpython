import CodexBAvocetasUnaUnidadPorPasoImpar

/- Codex B · R1214 · Avocetas. Se sigue el término aditivo de la fórmula afín en cada prefijo, con una cota inferior universal y un cargo máximo si hay resistencia. -/
namespace CodexBAvocetasElSumandoDeLaColumna
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElMayorSaltoEnCadaPeso (avanza salto cargo tramo antes)
open CodexBAvocetasDoceCargosConsecutivos (bloque suma doce)
open CodexBAvocetasUnaUnidadPorPasoImpar (total)

def extra : ℕ → ℕ → ℕ
| 0,_ => 0
| k+1,i => if iterar k i%2=0 then extra k i else 3*extra k i+2^k

theorem ultimo (k i : ℕ) : iterar (k+1) i=T (iterar k i) := by
  rw [sumar]
  simp only [iterar]

theorem par (h : x%2=0) : 2*T x=x := by
  unfold T
  split <;> omega

theorem impar_ultimo (h : x%2=1) : 2*T x=3*x+1 := by
  unfold T
  split <;> omega

theorem identidad (k i : ℕ) :
    2^k*iterar k i=3^peso k i*i+extra k i := by
  induction k with
  | zero => simp [iterar,peso,extra]
  | succ k ih =>
    rw [ultimo,pow_succ,mul_assoc,partes,extra]
    rcases Nat.mod_two_eq_zero_or_one (iterar k i) with h|h
    · rw [h,ite_eq_left rfl,add_zero,par h,ih]
    rw [h,ite_eq_right (by decide : (1:ℕ)≠0),impar_ultimo h,pow_succ,
      mul_add,mul_one,mul_left_comm (2^k),ih]
    ring

theorem minimo (k i : ℕ) : 3^peso k i≤extra k i+2^peso k i := by
  induction k with
  | zero => simp [extra,peso]
  | succ k ih =>
    rw [partes,extra]
    rcases Nat.mod_two_eq_zero_or_one (iterar k i) with h|h
    · rwa [h,ite_eq_left rfl,add_zero]
    have s := Nat.pow_le_pow_right (by decide : 0<2) (pocos k i)
    rw [h,ite_eq_right (by decide : (1:ℕ)≠0),pow_succ,pow_succ]
    omega

theorem maximo (u : i<2^d) (v : Resiste d i) (h : k≤d) :
    extra k i≤cargo (peso k i) := by
  induction k with
  | zero => simp [extra,peso,cargo]
  | succ k ih =>
    have b := ih (by omega)
    rw [partes,extra]
    rcases Nat.mod_two_eq_zero_or_one (iterar k i) with l|l
    · rwa [l,ite_eq_left rfl,add_zero]
    rw [l,ite_eq_right (by decide : (1:ℕ)≠0),cargo]
    have t := antes u v (by omega : k≤d)
    omega

theorem cero (h : i%2=1) (z : 0<k) : 1≤peso k i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z.ne'
  rw [peso,h]
  omega

end CodexBAvocetasElSumandoDeLaColumna
#print axioms CodexBAvocetasElSumandoDeLaColumna.ultimo
#print axioms CodexBAvocetasElSumandoDeLaColumna.par
#print axioms CodexBAvocetasElSumandoDeLaColumna.impar_ultimo
#print axioms CodexBAvocetasElSumandoDeLaColumna.identidad
#print axioms CodexBAvocetasElSumandoDeLaColumna.minimo
#print axioms CodexBAvocetasElSumandoDeLaColumna.maximo
#print axioms CodexBAvocetasElSumandoDeLaColumna.cero
