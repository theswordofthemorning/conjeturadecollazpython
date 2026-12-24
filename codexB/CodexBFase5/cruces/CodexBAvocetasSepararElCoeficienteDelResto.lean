import CodexBAvocetasTrasladarLasDosReuniones

/- Codex B · R1088 · Avocetas. Cuando M alcanza tres a la t, cada paso de la rama se reconoce por dos enteros. Ambos dependen del resto de M al dividirlo por dos a la t. -/
namespace CodexBAvocetasSepararElCoeficienteDelResto
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBAvocetasDecision (acierta lectura)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasElRestoAlSumarUno (resto identidad limite)
open CodexBAvocetasLosImparesDelBorde (fila mas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

theorem traslada (a x b : ℕ) : resto a (x+2^a*b)=resto a x := by
  have u := identidad a (x+2^a*b)
  rw [(alzar ..).1,(alzar ..).2] at u
  nlinarith only [u,identidad a x]

theorem reduce (a x : ℕ) :
    peso a x=peso a (x%2^a) ∧ resto a x=resto a (x%2^a) := by
  have p := (alzar a (x%2^a) (x/2^a)).2
  have q := traslada a (x%2^a) (x/2^a)
  rw [Nat.mod_add_div] at p q
  exact ⟨p,q⟩

def factor (t a m p : ℕ) := 2^(t-a)*3^peso a (fila m p)*(p+1)
def error (t a m p : ℕ) := 2^(t-a)*resto a (fila m p)

theorem codigos (A : a≤t) (g : 0<m) (h : 0<n) (l : m ≡ n [MOD 2^t]) (p : ℕ) :
    factor t a m p=factor t a n p ∧ error t a m p=error t a n p := by
  have b : fila m p ≡ fila n p [MOD 2^a] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    rw [mas g,mas h]
    exact (Nat.ModEq.of_dvd (pow_dvd_pow (2 : ℕ) A) l).mul_right _
  change fila m p%2^a=fila n p%2^a at b
  unfold factor error
  rw [(reduce a (fila m p)).1,(reduce a (fila m p)).2,
    (reduce a (fila n p)).1,(reduce a (fila n p)).2,b]
  exact ⟨rfl,rfl⟩

theorem separa (A : a≤t) (g : 0<m) (p : ℕ) :
    2^t*(iterar a (fila m p)+1)=m*factor t a m p+error t a m p := by
  calc
    _ = 2^(t-a)*(2^a*(iterar a (fila m p)+1)) := by
      rw [←mul_assoc,←pow_add,Nat.sub_add_cancel A]
    _ = _ := by rw [identidad,mas g];unfold factor error;ring

theorem cabe (A : a≤t) (B : 3^t≤m) (p : ℕ) : error t a m p<m := by
  apply lt_of_lt_of_le _ B
  calc
    _ < 3^(t-a)*3^a := Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide) _)
      (limite ..) (by positivity)
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel A]

end CodexBAvocetasSepararElCoeficienteDelResto
#print axioms CodexBAvocetasSepararElCoeficienteDelResto.traslada
#print axioms CodexBAvocetasSepararElCoeficienteDelResto.reduce
#print axioms CodexBAvocetasSepararElCoeficienteDelResto.codigos
#print axioms CodexBAvocetasSepararElCoeficienteDelResto.separa
#print axioms CodexBAvocetasSepararElCoeficienteDelResto.cabe
