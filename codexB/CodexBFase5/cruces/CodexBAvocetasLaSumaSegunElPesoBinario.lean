import CodexBAvocetasLaListaExactaDeSalidas

/- Codex B · R1188 · Avocetas. Los dos levantamientos binarios de cada índice suman el mismo factor al polinomio de los pesos. La fórmula vale también si se cuenta sólo a los impares. -/
namespace CodexBAvocetasLaSumaSegunElPesoBinario
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno testigo)
open CodexBAvocetasLaListaExactaDeSalidas (Piso criterio escalon)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

def valor (a b d w : ℕ) := a^w*b^(d-w)

def indice (a b d i : ℕ) := valor a b d (peso d i)

def solo (a b d i : ℕ) := if i%2=1 then indice a b d i else 0

theorem agrega (l : w≤d) (a b : ℕ) :
    valor a b (d+1) w=b*valor a b d w ∧ valor a b (d+1) (w+1)=a*valor a b d w := by
  unfold valor
  rw [show d+1-w=d-w+1 by omega,show d+1-(w+1)=d-w by omega,pow_succ,pow_succ]
  constructor <;> ring

theorem dos (a b d i : ℕ) :
    indice a b (d+1) i+indice a b (d+1) (2^d+i)=(a+b)*indice a b d i := by
  have h := alzar d i 1
  rw [mul_one,mul_one] at h
  have r : iterar d i%2+(iterar d i+3^peso d i)%2=1 := by
    have u := impar (peso d i)
    omega
  have e := agrega (pocos d i) a b
  unfold indice
  rw [add_comm (2^d),partes,partes,h.1,h.2]
  rcases Nat.mod_two_eq_zero_or_one (iterar d i) with t|t
  · rw [t,show (iterar d i+3^peso d i)%2=1 by omega,add_zero,e.1,e.2]
    ring
  rw [t,show (iterar d i+3^peso d i)%2=0 by omega,add_zero,e.1,e.2]
  ring

theorem dos_impares (a b i : ℕ) (l : 1≤d) :
    solo a b (d+1) i+solo a b (d+1) (2^d+i)=(a+b)*solo a b d i := by
  have u : 2 ∣ 2^d := pow_one 2 ▸ pow_dvd_pow 2 l
  unfold solo
  rw [show (2^d+i)%2=i%2 by omega]
  split
  · exact dos ..
  simp

theorem suma (a b d : ℕ) :
    ∑ i∈range (2^(d+1)), solo a b (d+1) i=a*(a+b)^d := by
  induction d with
  | zero =>
    norm_num [solo,indice,valor,peso,sum_range_succ]
  | succ d ih =>
    rw [pow_succ 2 (d+1),mul_two,sum_range_add,←sum_add_distrib]
    simp_rw [dos_impares a b _ (by omega : 1≤d+1)]
    rw [←Finset.mul_sum,ih,pow_succ]
    ring

end CodexBAvocetasLaSumaSegunElPesoBinario
#print axioms CodexBAvocetasLaSumaSegunElPesoBinario.agrega
#print axioms CodexBAvocetasLaSumaSegunElPesoBinario.dos
#print axioms CodexBAvocetasLaSumaSegunElPesoBinario.dos_impares
#print axioms CodexBAvocetasLaSumaSegunElPesoBinario.suma
