import CodexBAvocetasInfinitosGanadoresAunSinPlazo

/- Codex B · R1496 · Avocetas. Si cierta copia del primer paso es una unidad menos que un múltiplo suficientemente profundo de tres, un origen menor llega al mismo valor. -/
namespace CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso
open Salidas (T iterar sumar)
open CodexBAvocetasCincoNivelesDeMargen (ceros)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida)
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo anterior)
open CodexBAvocetasDosListasParaElMismoDestino (conPlazo libres con sin menos)
open CodexBAvocetasUnCortePosteriorQueSirveSiempre (plazo)
open CodexBAvocetasElCosteDeRetirarElPlazo (factor densidad superan)
open CodexBAvocetasInfinitosGanadoresAunSinPlazo (sin_techo)
open CodexBPasoTernario (ajusta)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}

theorem largo (s : ℕ) : 3*2^s*2^(2*(s+2))<3^(2*(s+2)) := by
  have h := Nat.pow_le_pow_left (by decide : 2*2^2≤3^2) (s+2)
  rw [mul_pow,←pow_mul,←pow_mul] at h
  apply lt_of_lt_of_le _ h
  apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
  rw [pow_add,mul_comm 3]
  exact Nat.mul_lt_mul_of_pos_left (by decide : 3<2^2) (by positivity)

theorem menor (g : 3*2^s*2^h<3^h) (e : 2^s*(3*n+1)+1=3^h*b) :
    2^h*b<n+1 := by
  have l : 2^s*(3*n+1)+1≤3*2^s*(n+1) := by
    have u : 0<2^s := by positivity
    rw [mul_add]
    nlinarith only [u]
  refine Nat.lt_of_mul_lt_mul_left (show 3^h*(2^h*b)<3^h*(n+1) from ?_)
  calc
    _ = (2^s*(3*n+1)+1)*2^h := by rw [e];ring
    _ ≤ 3*2^s*(n+1)*2^h := Nat.mul_le_mul_right _ l
    _ = 3*2^s*2^h*(n+1) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right g (Nat.succ_pos _)

theorem socio (p : 0<n) (h : 2^s*(3*n+1)+1=3^(2*(s+2))*b) :
    ∃x<n,∃k,iterar k x=T n := by
  by_cases q : n%2=0
  · exact ⟨n/2,by omega,0,by rw [iterar,T];split <;> omega⟩
  have t : 2*T n=3*n+1 := by rw [T];split <;> omega
  have u : 0<b := by
    by_contra! c
    rw [show b=0 by omega,mul_zero] at h
    omega
  let r := 2*(s+2)
  have w : 0<2^r*b := by positivity
  have l := menor (largo s) h
  have e := salida (n:=2^r*b-1) (show 2^r*b-1+1=2^r*b by omega)
  have j : iterar r (2^r*b-1)=2^(s+1)*T n := by
    rw [pow_succ,mul_assoc,t]
    dsimp [r] at e ⊢
    omega
  exact ⟨2^r*b-1,by dsimp [r];omega,r+(s+1),
    by rw [sumar,j,(ceros ..).1]⟩

end CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso
#print axioms CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso.largo
#print axioms CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso.menor
#print axioms CodexBAvocetasElCaminoImparQueVuelveAlPrimerPaso.socio
