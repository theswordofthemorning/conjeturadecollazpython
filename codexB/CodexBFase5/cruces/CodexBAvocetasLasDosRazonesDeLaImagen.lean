import CodexBAvocetasDosSumandosParaLaImagen

/- Codex B · R1347 · Avocetas. Cotas geométricas uniformes en cada altura a partir del umbral de tres quintos. -/
namespace CodexBAvocetasLasDosRazonesDeLaImagen
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLaSumaSegunElPesoBinario (indice valor dos)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasGanarPorLaPendiente (Domina)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Menor Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda arbol caracteriza)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasDosSumandosParaLaImagen (pesadas destinos corte todos)

theorem quinta (h : a^5≤b^5) : a≤b := by
  by_contra! l
  exact h.not_gt (Nat.pow_lt_pow_left l (by decide : 5≠0))

theorem poco (d : ℕ) : 3^(3*d/5)*30^d≤2^d*29^d := by
  apply quinta
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm d 5,pow_mul 30,mul_pow (2^d),
    ←pow_mul 2,←pow_mul 29,mul_comm d 5,pow_mul 2,pow_mul 29]
  have h := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3*d/5*5≤3*d)
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [pow_mul 3,←mul_pow,←mul_pow]
  exact Nat.pow_le_pow_left (by decide) d

theorem alto (l : 3*d≤5*w) (t : w≤d) :
    5^d*51^d≤(2^d*50^d)*valor 3 2 d w := by
  have q : 108^d≤(valor 3 2 d w)^5 := by
    let e := 5*w-3*d
    have s : 3*d+e=w*5 := by unfold e;omega
    have v : e+(d-w)*5=2*d := by unfold e;omega
    rw [valor,mul_pow,←pow_mul,←pow_mul,←s,pow_add,mul_assoc]
    have m : 108^d=3^(3*d)*(2^e*2^((d-w)*5)) := by
      rw [←pow_add,v,pow_mul,pow_mul,←mul_pow]
      rfl
    rw [m]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
  apply quinta
  rw [mul_pow (2^d*50^d)]
  refine le_trans ?_ (Nat.mul_le_mul_left _ q)
  rw [←mul_pow,←mul_pow,←pow_mul,←pow_mul,mul_comm d 5,pow_mul,pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by decide) d

end CodexBAvocetasLasDosRazonesDeLaImagen
#print axioms CodexBAvocetasLasDosRazonesDeLaImagen.quinta
#print axioms CodexBAvocetasLasDosRazonesDeLaImagen.poco
#print axioms CodexBAvocetasLasDosRazonesDeLaImagen.alto
