import CodexBLaFaseDeLaCopia

/- Codex B · R381. Se baja cualquier repetición a la palabra de origen y se sube toda igualdad en posiciones múltiplos de la escala. -/
namespace CodexBCadaBloqueLeeUnaLetra
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBLaFaseDeLaCopia (copia Marca fase)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s c w z : ℕ → ℕ} {a b d h i j k L m n p q r t u v x y H N A B I J K : ℕ}
set_option maxHeartbeats 2250000

theorem coloca (p : 0<L) (c s : ℕ → ℕ) (i u : ℕ) :
    copia L c s (i*L+u) = if u%L=L-1 then s (i+u/L) else c (u%L) := by
  rw [copia,mul_comm i,Nat.mul_add_mod,add_comm (L*i),Nat.add_mul_div_left _ _ p,add_comm (u/L)]

theorem fin (p : 0<L) (c s : ℕ → ℕ) (i : ℕ) :
    copia L c s (i*L+(L-1))=s i := by
  rw [coloca p,Nat.mod_eq_of_lt (by omega : L-1<L),
    Nat.div_eq_of_lt (by omega : L-1<L),add_zero,ite_eq_left rfl]

theorem lee (p : 0<L) (c s : ℕ → ℕ) (i t : ℕ) :
    copia L c s (i+(t*L+(L-1)-i%L))=s (i/L+t) := by
  have e := Nat.mod_lt i p
  have u := Nat.mod_add_div i L
  rw [show i+(t*L+(L-1)-i%L)=(i/L+t)*L+(L-1) by rw [add_mul,mul_comm (i/L)];omega]
  exact fin p _ _ _

theorem baja (g : Marca L d c) (v : L≤K) (e : Igual (copia L c s) i j K) :
    Igual s (i/L) (j/L) (K/L) := by
  have w := g.largo
  have p : 0<L := by omega
  have o := fase g v e
  intro t b
  have r := (Nat.le_div_iff_mul_le p).mp (Nat.succ_le_of_lt b)
  rw [Nat.succ_mul] at r
  have h := e (t*L+(L-1)-i%L) (by omega)
  rw [lee p,o,lee p] at h
  exact h

theorem sube (p : 0<L) (e : Igual s i j (K/L)) :
    Igual (copia L c s) (i*L) (j*L) K := by
  intro u w
  rw [coloca p,coloca p]
  split
  · rename_i h
    have y := Nat.mod_add_div u L
    apply e
    apply (Nat.le_div_iff_mul_le p).mpr
    rw [Nat.succ_mul,mul_comm (u/L)]
    omega
  rfl

theorem divide (g : Marca L d c) (v : L≤K) (e : Igual (copia L c s) i j K) (t : i<j) :
    i/L<j/L := by
  have h := fase g v e
  have f := Nat.mod_add_div i L
  have w := Nat.mod_add_div j L
  exact Nat.lt_of_mul_lt_mul_left (by omega : L*(i/L)<L*(j/L))

end CodexBCadaBloqueLeeUnaLetra
#print axioms CodexBCadaBloqueLeeUnaLetra.coloca
#print axioms CodexBCadaBloqueLeeUnaLetra.fin
#print axioms CodexBCadaBloqueLeeUnaLetra.lee
#print axioms CodexBCadaBloqueLeeUnaLetra.baja
#print axioms CodexBCadaBloqueLeeUnaLetra.sube
#print axioms CodexBCadaBloqueLeeUnaLetra.divide
