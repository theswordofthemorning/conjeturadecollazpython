import CodexBAvocetasUnaEntradaPorResto

/- Codex B · R705 · Avocetas. Cada reloj anterior al comienzo de la ventana da una ecuación con una sola escala combinada, acotada en función de d. -/
namespace CodexBAvocetasReducirLaFechaTemprana
open Salidas (iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasFilaDeUves (N V)
open CodexBAvocetasDosBordes (suma W)
open CodexBAvocetasTodasLasExcepciones (refleja)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasCuantasEscalas (limite)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def salto (n u : ℕ) := 2^(n-4)*9*3^u
def Evento (j n u p q i : ℕ) :=
  iterar n (iterar j (V i)+salto n u*p)=iterar j (V i)+salto n u*q

variable {d i j p q k n : ℕ}

theorem grande (l : 4≤n) (u : ℕ) : 2^n≤2*salto n u := by
  have g : 2^n=2^(n-4)*16 := by rw [show (16:ℕ)=2^4 by decide,←pow_add,Nat.sub_add_cancel l]
  unfold salto
  have t := Nat.le_mul_of_pos_right (2^(n-4)*9) (show 0<3^u by positivity)
  omega

theorem paso (r : j≤d+1) (i p k : ℕ) :
    iterar j (N d i (p*3^k))=iterar j (V i)+salto (d+5-j) (peso j (V i))*3^k*p := by
  rw [CodexBAvocetasFilaDeUves.traduce,CodexBAvocetasUltimos.rama]
  have h : 2^(d+1)=2^j*2^(d+1-j) := by rw [←pow_add,Nat.add_sub_of_le r]
  rw [h,mul_assoc,(alzar ..).1,salto,show d+5-j-4=d+1-j by omega,pow_add]
  ring

theorem origen (r : j≤d+1) (l : i<2^d) :
    iterar j (V i)<salto (d+5-j) (peso j (V i)) := by
  have f := suma (refleja l)
  rw [show 2^(d+1)*9=2^j*(2^(d+1-j)*9) by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le r]] at f
  have a := interior f (by unfold W;omega)
  rw [salto,show d+5-j-4=d+1-j by omega,mul_comm]
  exact a

theorem reduce (r : j≤d) (l : i<2^d) (b : 0<p) (t : p≤3)
    (g : iterar (d+5) (N d i (p*3^k))=iterar j (N d i (q*3^k))) :
    k≤d+5-j+1 ∧ ∃ u<d+7, peso j (V i)≤u ∧ Evento j (d+5-j) u p q i := by
  have h : j≤d+1 := by omega
  have a : j+(d+5-j)=d+5 := by omega
  rw [←a,sumar,paso h,paso h] at g
  have v := limite (by omega : 2≤d+5-j) b t (origen h l) (grande (by omega) _) g
  have f := pocos j (V i)
  refine ⟨v,peso j (V i)+k,by omega,by omega,?_⟩
  unfold Evento
  rw [show salto (d+5-j) (peso j (V i)+k)=salto (d+5-j) (peso j (V i))*3^k by
    unfold salto;rw [pow_add];ring]
  exact g

end CodexBAvocetasReducirLaFechaTemprana
#print axioms CodexBAvocetasReducirLaFechaTemprana.grande
#print axioms CodexBAvocetasReducirLaFechaTemprana.paso
#print axioms CodexBAvocetasReducirLaFechaTemprana.origen
#print axioms CodexBAvocetasReducirLaFechaTemprana.reduce
