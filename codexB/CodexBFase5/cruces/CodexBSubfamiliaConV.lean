import CodexBCruzarConV

/- Codex B · Un certificado del árbol inverso y una progresión
   de cada lado bastan para extender el cruce a todas las filas. -/
namespace CodexBSubfamiliaConV
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBRedPorPrimerCorte (sigue)
open CodexBEnsayoDeCorte (permite)
open CodexBUltimoBrazo (V)
open CodexBArranque (P Padre)
open CodexBCruzarConV (Cruce)
open CodexBArbolDeSalida (arbol)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x d : ℕ}

def prueba : ℕ → ℕ → Bool
 | 0,_ => true
 | d+1,x => decide (permite x) && prueba d (T x)

theorem valida (p : prueba d x=true) : sigue permite x d := by
  induction d generalizing x with
  | zero => intro i l;omega
  | succ d ih =>
    rw [prueba,Bool.and_eq_true,decide_eq_true_eq] at p
    rintro (_|i) a
    · rw [iterar];exact p.1
    rw [iterar]
    exact ih p.2 i (by omega)

structure Datos where
  r : ℕ
  t : ℕ
  d : ℕ
  h : ℕ
  s : ℕ
  j : ℕ
  k : ℕ
  altura : ℕ

namespace Datos
def X (f : Datos) (n : ℕ) := P f.r (f.t+2^f.d*3^f.h*n)
def Y (f : Datos) (n : ℕ) := P f.s (f.j+3^f.k*n)
def m (f : Datos) := 589824*3^f.h
def u (f : Datos) := f.m*2^f.d
def a (f : Datos) := 589824*3^f.k
def v (f : Datos) := 3*f.a

def correcto (f : Datos) :=
  Padre f.r ∧ Padre f.s ∧ 2187∣f.m ∧ 4374∣f.v ∧
  f.Y 0<f.X 0 ∧ f.a≤f.u ∧ 2*f.X 0<V (f.Y 0) ∧ 2*f.u≤f.v ∧
  prueba f.d (f.X 0)=true ∧ iterar f.d (f.X 0)=V (f.Y 0) ∧
  3^peso f.d (f.X 0)*f.m=f.v ∧ ¬permite (V (f.Y 0)) ∧
  arbol f.altura (f.X 0) f.u (V (f.Y 0)) f.v=true

instance (f : Datos) : Decidable f.correcto := by unfold correcto Padre;infer_instance

theorem origen (f : Datos) (n : ℕ) : f.X n=f.X 0+f.u*n := by
  unfold X P u m
  ring

theorem destino (f : Datos) (n : ℕ) : f.Y n=f.Y 0+f.a*n := by
  unfold Y P a
  ring

theorem punto (f : Datos) (n : ℕ) : V (f.Y n)=V (f.Y 0)+f.v*n := by
  rw [destino f n,V,V,v];ring

theorem misma {v : ℕ} (e : 4374∣v) (z n : ℕ) : permite (z+v*n) ↔ permite z := by
  obtain ⟨k,rfl⟩ := e
  unfold permite
  rw [show z+4374*k*n=z+2*(2187*(k*n)) by ring,Nat.add_mul_mod_self_left,
      show 2*(2187*(k*n))=2187*(2*(k*n)) by ring,Nat.add_mul_mod_self_left]

theorem general (f : Datos) (p : f.correcto) (n : ℕ) : Cruce (f.X n) (f.Y n) f.d := by
  obtain ⟨r,s,w,c,l,b,t,e,h,g,i,k,u⟩ := p
  have o : f.X n=f.X 0+f.m*(2^f.d*n) := by rw [origen f n,Datos.u,mul_assoc]
  have a : sigue permite (f.X n) f.d := by
    rw [o,CodexBCortePorPadre.bits w]
    exact valida h
  have v' : iterar f.d (f.X n)=V (f.Y n) := by
    rw [o,mul_left_comm f.m,(alzar _ _ _).1,g,←mul_assoc,i,punto f n]
  have z : ¬permite (V (f.Y n)) := by rwa [punto f n,misma c]
  apply CodexBCruzarConV.certifica
  · exact CodexBRedAmpliada.via (CodexBNudoDeV.dentro r _)
  · exact CodexBRedAmpliada.via (CodexBNudoDeV.dentro s _)
  · rw [origen f n,destino f n]
    exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right n b)
  · rw [origen f n,punto f n,mul_add,←mul_assoc 2]
    exact Nat.add_lt_add_of_lt_of_le t (Nat.mul_le_mul_right n e)
  · have m := CodexBArbolDeSalida.certifica (n:=n) u
    rw [←origen,←punto] at m
    exact m ⟨⟨_,a,v'⟩,z⟩
  · exact a
  · exact v'
  exact z

end Datos
end CodexBSubfamiliaConV
#print axioms CodexBSubfamiliaConV.valida
#print axioms CodexBSubfamiliaConV.Datos.general
