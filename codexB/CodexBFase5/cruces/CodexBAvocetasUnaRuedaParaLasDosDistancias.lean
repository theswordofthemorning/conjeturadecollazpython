import CodexBAvocetasLasDosDistanciasAlMayorInverso

/- Codex B · R1614 · Avocetas. Una tabla finita de enteros acota los inversos por distancia orientada al máximo del bloque. La misma entrada admite las dos orientaciones posibles. -/
namespace CodexBAvocetasUnaRuedaParaLasDosDistancias
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLasDosDistanciasAlMayorInverso (arriba abajo posterior anterior)

def pago (Q X Y : ℕ) := Q*X/Y+1
def tabla (Q B i : ℕ) := max (pago Q (2^i) (arriba i)) (pago Q (abajo (B-i)) (2^(B-i)))
def lugar (B p i : ℕ) := if p≤ i then i-p else B+i-p

theorem cubre {r : ℚ} (u : 0<Y) (h : r*(Y:ℚ)≤(X:ℚ)) (Q : ℕ) :
    (Q:ℚ)*r≤(pago Q X Y:ℚ) := by
  have a : Q*X<pago Q X Y*Y := (Nat.div_lt_iff_lt_mul u).mp (Nat.lt_succ_self _)
  apply (le_of_mul_le_mul_right _ (by exact_mod_cast u : (0:ℚ)<Y))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (by exact_mod_cast a.le)

theorem cabe (hp : p<B) (hi : i<B) : lugar B p i<B := by
  unfold lugar
  split <;> omega

theorem unica (hp : p<B) (hi : i<B) (hj : j<B) (e : lugar B p i=lugar B p j) : i=j := by
  unfold lugar at e
  split_ifs at e <;> omega

theorem precio (hp : p<B) (h : inversa (m+i) n≤ inversa (m+p) n)
    (u : inversa (m+p) n≤1) (Q : ℕ) :
    (Q:ℚ)*inversa (m+i) n≤(tabla Q B (lugar B p i):ℚ) := by
  by_cases a : p≤ i
  · have e : m+p+(i-p)=m+i := by omega
    have c := posterior (j:=m+p) (i:=i-p) (by rwa [e]) u
    rw [e] at c
    have b := cubre (X:=2^(i-p)) (by unfold arriba;positivity) (by simpa using c :
      inversa (m+i) n*(arriba (i-p):ℚ)≤((2^(i-p):ℕ):ℚ)) Q
    rw [lugar,ite_eq_left a,tabla]
    exact b.trans (Nat.cast_le.mpr (le_max_left ..))
  have e : m+i+(p-i)=m+p := by omega
  have c := anterior (j:=m+i) (i:=p-i) (by rwa [e]) (by rwa [e] : inversa (m+i+(p-i)) n≤1)
  have b := cubre (Y:=2^(p-i)) (by positivity) (by simpa using c :
    inversa (m+i) n*((2^(p-i):ℕ):ℚ)≤(abajo (p-i):ℚ)) Q
  rw [lugar,ite_eq_right a,tabla,show B-(B+i-p)=p-i by omega]
  exact b.trans (Nat.cast_le.mpr (le_max_right ..))

end CodexBAvocetasUnaRuedaParaLasDosDistancias
#print axioms CodexBAvocetasUnaRuedaParaLasDosDistancias.cubre
#print axioms CodexBAvocetasUnaRuedaParaLasDosDistancias.cabe
#print axioms CodexBAvocetasUnaRuedaParaLasDosDistancias.unica
#print axioms CodexBAvocetasUnaRuedaParaLasDosDistancias.precio
