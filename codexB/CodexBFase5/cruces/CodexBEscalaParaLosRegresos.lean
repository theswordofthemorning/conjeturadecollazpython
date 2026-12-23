import CodexBPresupuestoDeColores
import CodexBSeisArranques

/- Codex B · R233. Un descenso en d enlaces reales disminuye
   al menos un nivel de la escala entera. Sólo hace falta una
   escala común para d acotado por el número de colores. -/
namespace CodexBEscalaParaLosRegresos
open Salidas (iterar)
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo impares)
open CodexBPalabrasDeCincoLetras (tiempo cuenta avanza mantiene cotas)
open CodexBInduccionEnCincoLetras (positivo)
open CodexBCircuitoDeMinimos (suma)
open CodexBErrorDeOchoUnidades (pasos)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y n d D a b K : ℕ}
set_option maxHeartbeats 1900000

def nivel (D x : ℕ) := Nat.log 2 (x^D)
def escala (K : ℕ) := 2*3^K

theorem orden (D : ℕ) (v : x≤y) : nivel D x≤nivel D y :=
  Nat.log_mono_right (Nat.pow_le_pow_left v _)

theorem suma_log (p : 0<x) (D : ℕ) : Nat.log 2 (x*2^D)=Nat.log 2 x+D := by
  induction D with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,←mul_assoc,Nat.log_mul_base (by decide) (by positivity),ih];omega

theorem paso (D : ℕ) (p : Sitio x) : nivel D (U x)≤nivel D x+D := by
  have g := CodexBCuatroPasosDeUve.maximo p
  have a := positivo p
  have r : U x≤x*2 := by omega
  have t := orden D r
  unfold nivel at t ⊢
  rwa [mul_pow,suma_log (by positivity)] at t

theorem cae (p : 0<y) (t : 2*y^D≤x^D) : nivel D y<nivel D x := by
  have g := Nat.log_mono_right (b:=2) t
  rw [mul_comm 2,Nat.log_mul_base (by decide) (by positivity)] at g
  exact g

theorem binomio (y v d : ℕ) : (y+d*v)*y^d≤y*(y+v)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ]
    calc
      _ ≤ (y+d*v)*y^d*(y+v) := by
        rw [Nat.succ_mul]
        nlinarith only [show 0≤d*v*v*y^d by positivity]
      _ ≤ y*(y+v)^d*(y+v) := Nat.mul_le_mul_right _ ih
      _ = _ := mul_assoc ..

theorem mitad (p : 0<y) (l : y≤x) (g : y≤D*(x-y)) : 2*y^D≤x^D := by
  have t := binomio y (x-y) D
  rw [Nat.add_sub_of_le l] at t
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = (y+y)*y^D := by ring
    _ ≤ (y+D*(x-y))*y^D := Nat.mul_le_mul_right _ (Nat.add_le_add_left g _)
    _ ≤ _ := t

theorem relojes (p : Sitio x) (n : ℕ) :
    suma largo U x n=tiempo x n ∧ suma impares U x n=cuenta x n := by
  induction n with
  | zero => rw [suma,suma,cuenta,tiempo,Reinicios.peso];exact ⟨rfl,rfl⟩
  | succ n ih =>
    have e : tiempo x (n+1)=tiempo x n+largo (U^[n] x) := by
      rw [CodexBPalabrasDeCincoLetras.suma]
      simp only [tiempo,add_zero]
    rw [suma,suma,ih.1,ih.2,e,cuenta,cuenta,e,Cota.sumaPeso,avanza,
      (CodexBRetornoDeLetras.concreta_de (mantiene p n)).2.2.2]
    exact ⟨rfl,rfl⟩

theorem error (p : Sitio x) (n : ℕ) :
    2^tiempo x n*U^[n] x ≤ 3^cuenta x n*x+16^n := by
  have a := pasos (x:=x) (f:=U) (fun i=>⟨mantiene p i,le_rfl⟩) n
  rwa [(relojes p n).1,(relojes p n).2] at a

theorem contrae (_p : Sitio x) (e : U^[d] x<x) :
    3^cuenta x d < 2^tiempo x d := by
  have g := BasesPadres.cota (tiempo x d) x
  rw [avanza] at g
  exact Nat.lt_of_mul_lt_mul_right (g.trans_lt (Nat.mul_lt_mul_of_pos_left e (by positivity)))

theorem brecha (p : Sitio x) (e : U^[d] x<x) (k : d≤K)
    (u : 2*16^K≤U^[d] x) : U^[d] x≤escala K*(x-U^[d] x) := by
  let y := U^[d] x
  have v := (Nat.mul_le_mul_right y (show 3^cuenta x d+1 ≤ 2^tiempo x d from contrae p e)).trans
    (error p d)
  rw [add_mul,one_mul] at v
  have t : 16^d≤16^K := Nat.pow_le_pow_right (by decide) k
  have a := Nat.pow_le_pow_right (by decide : 0<3)
    ((CodexBInduccionEnCincoLetras.peso p d).trans k)
  have g : y≤2*(3^cuenta x d*(x-y)) := by
    have z : 3^cuenta x d*x=3^cuenta x d*y+3^cuenta x d*(x-y) := by
      rw [←mul_add,Nat.add_sub_of_le e.le]
    unfold y at *
    omega
  rw [escala,mul_assoc]
  exact g.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a))

theorem baja (p : Sitio x) (e : U^[d] x<x) (k : d≤K)
    (u : 2*16^K≤U^[d] x) : nivel (escala K) (U^[d] x)<nivel (escala K) x := by
  have a := positivo (mantiene p d)
  exact cae a (mitad a e.le (brecha p e k u))

end CodexBEscalaParaLosRegresos
#print axioms CodexBEscalaParaLosRegresos.paso
#print axioms CodexBEscalaParaLosRegresos.binomio
#print axioms CodexBEscalaParaLosRegresos.relojes
#print axioms CodexBEscalaParaLosRegresos.error
#print axioms CodexBEscalaParaLosRegresos.contrae
#print axioms CodexBEscalaParaLosRegresos.brecha
#print axioms CodexBEscalaParaLosRegresos.baja

