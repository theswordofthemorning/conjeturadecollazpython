import CodexBAvocetasContraccion

/- Codex B · R655 · Avocetas. Si una rama alcanza el extremo de otra, basta conservar una ventana final de tamaño fijo. Los dos relojes pueden ser distintos. -/
namespace CodexBAvocetasUltimos
open Salidas (iterar sumar)
open Reinicios (peso alzar)
open CodexBPesoDeUnaOrbitaAcotada (Acotada)
open CodexBAvocetasContraccion
open CodexBAvocetasDemora (baja)
open CodexBAvocetasCorte (sube)
open CodexBAvocetasCopias (Visita puntas)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def rama (x d p : ℕ) := x+2^d*p

variable {x M P p q d j k e : ℕ}

theorem corta (j k x q : ℕ) :
    iterar j (rama x (j+k) q)=iterar j x+2^k*3^peso j x*q := by
  rw [rama,pow_add,mul_assoc,(alzar ..).1]
  ring

theorem final (u : Acotada x M) (r : p≤P) (d e : ℕ) :
    iterar (d+e) (rama x d p) ≤ 2^e*(M+P)*3^peso d x := by
  rw [sumar,rama,(alzar ..).1,mul_assoc (2^e),add_mul]
  apply le_trans (sube ..)
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add ((u d).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by rw [mul_comm]; exact Nat.mul_le_mul_right _ r)

theorem reciente (a : 0<x) (u : Acotada x M) (r : p≤P) (t : 0<q)
    (g : iterar j (rama x (j+k) q)=iterar (j+k+e) (rama x (j+k) p)) :
    k<radio M P e := by
  apply distancia (positivo a j) (mueve u j)
  apply Nat.le_of_mul_le_mul_right (c:=3^peso j x) _ (by positivity)
  calc
    _ ≤ 2^k*3^peso j x*q := Nat.le_mul_of_pos_right _ t
    _ ≤ iterar j (rama x (j+k) q) := by rw [corta];omega
    _ = _ := g
    _ ≤ 2^e*(M+P)*3^peso (j+k) x := final u r _ _
    _ = _ := by rw [Cota.sumaPeso,pow_add];ring

theorem cero (u : Acotada x M) (r : 0<p) (b : 2^e*M<3^peso d x)
    (g : iterar j (rama x d 0)=iterar (d+e) (rama x d p)) : False := by
  apply b.not_ge
  have t := Nat.mul_le_mul_left (2^e) (u j)
  simp only [rama,mul_zero,add_zero] at g
  rw [g,sumar] at t
  have l := (baja ..).trans t
  rw [(alzar ..).1] at l
  exact (Nat.le_mul_of_pos_right _ r).trans ((Nat.le_add_left ..).trans l)

theorem acorta (a : 0<x) (u : Acotada x M) (r : p≤P)
    (b : 2^e*M<3^peso (d+radio M P e) x)
    (g : Visita (d+radio M P e+e) (rama x (d+radio M P e) q)
      (iterar (d+radio M P e+e) (rama x (d+radio M P e) p))) :
    Visita (radio M P e+e) (iterar d (rama x (d+radio M P e) q))
      (iterar (radio M P e+e) (iterar d (rama x (d+radio M P e) p))) := by
  obtain ⟨i,l,f⟩ := g
  by_cases t : q=0 ∧ p=0
  · rw [t.1,t.2]
    exact ⟨_,le_rfl,rfl⟩
  have z : 0<q := by
    by_contra! n
    have n' : q=0 := by omega
    subst q
    exact cero u (by omega) b f
  have h : d≤ i := by
    by_contra! n
    obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le (show i≤d+radio M P e by omega)
    rw [g] at f
    have s := reciente a u r z f
    omega
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨w,by omega,by rw [←sumar,←sumar,←add_assoc];exact f⟩

end CodexBAvocetasUltimos
#print axioms CodexBAvocetasUltimos.corta
#print axioms CodexBAvocetasUltimos.final
#print axioms CodexBAvocetasUltimos.reciente
#print axioms CodexBAvocetasUltimos.cero
#print axioms CodexBAvocetasUltimos.acorta
