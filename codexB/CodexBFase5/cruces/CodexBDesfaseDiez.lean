import CodexBListaCorta

/- Codex B · La normalización por las potencias no acumula
   un error por enlace. Dos desplazamientos fijos se transportan
   al componer todas las aristas. -/
namespace CodexBDesfaseDiez
open Salidas Reinicios CodexBArranque CodexBNudoDeV CodexBCincoPuertas
open CodexBUltimoBrazo CodexBFichaCorta CodexBDosExcepciones CodexBDosPasosCortos
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z r s d k a b f c l : ℕ}

def Banda (d k x y l : ℕ) :=
  3^k*(x+1)<2^d*(y+1) ∧ 2^d*(y+10)<3^k*(x+l)

def techo (r : ℕ) := if r%65536=47867 then 5 else 10

def apto (r : ℕ) := decide (r+10<589824 ∧
  65536*(6561*iterar 16 r+126465)<3^(peso 16 r+8)*(r+10))

theorem inferior (d x : ℕ) : 3^peso d x*(x+1)≤2^d*(iterar d x+1) := by
  induction d generalizing x with
  | zero => simp only [peso,iterar,pow_zero,one_mul,le_refl]
  | succ d ih =>
    have q : 3^(x%2)*(x+1)≤2*(T x+1) := by
      rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [T,h] <;> norm_num <;> omega
    rw [peso,iterar,pow_add,pow_succ']
    calc
      _ = 3^peso d (T x)*(3^(x%2)*(x+1)) := by ring
      _ ≤ 3^peso d (T x)*(2*(T x+1)) := Nat.mul_le_mul_left _ q
      _ = 2*(3^peso d (T x)*(T x+1)) := by ring
      _ ≤ 2*(2^d*(iterar d (T x)+1)) := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by ring

theorem uno (p : iterar d x=V y) (m : peso d x=k+1) : 3^k*(x+1)<2^d*(y+1) := by
  have h := inferior d x
  rw [p,V,m,pow_succ',mul_assoc] at h
  have t := h.trans_lt (Nat.mul_lt_mul_of_pos_left
    (by omega : 3*y+1+1<3*(y+1)) (by positivity : 0<2^d))
  rw [mul_left_comm (2^d)] at t
  exact Nat.lt_of_mul_lt_mul_left t

theorem constante (p : Padre s) (j : ℕ) :
    4096*iterar 12 (puerta s+4096*j)≤6561*(puerta s+4096*j)+7681 := by
  have e : 4096*iterar 12 (puerta s)≤6561*puerta s+7681 := by
    rcases (rasgo (CodexBPadresAltos.todas p)).2.1 with t|t|t|t|t <;>
      rw [puerta,t] <;> decide +kernel
  rw [(levanta (cinco p) j).1];omega

theorem traslada (p : En r x) (h : apto r=true) :
    65536*(6561*iterar 16 x+126465)<3^(peso 16 r+8)*(x+10) := by
  rw [apto,decide_eq_true_eq] at h
  rw [origen p]
  generalize x/589824=n
  have e : iterar 16 (P r n)=iterar 16 r+3^(2+peso 16 r)*n :=
    (CodexBResiduoTrazo.avanza r 16 2 n).1
  have g := Nat.add_lt_add_right h.2 (3^(peso 16 r+8)*(589824*n))
  rw [e,P]
  calc
    _ = 65536*(6561*iterar 16 r+126465)+3^(peso 16 r+8)*(589824*n) := by rw [pow_add 3 2,pow_add 3 (peso 16 r)];ring
    _ < 3^(peso 16 r+8)*(r+10)+3^(peso 16 r+8)*(589824*n) := g
    _ = _ := by ring

theorem cinco_cerca (p : x%65536=47867) :
    65536*(6561*iterar 16 x+126465)<3^(peso 16 x+8)*(x+5) := by
  have e := alzar 16 47867 (x/65536)
  rw [show 47867+2^16*(x/65536)=x by omega,show peso 16 47867=12 by decide +kernel,
    show iterar 16 47867=388178 by decide +kernel] at e
  rw [e.2,e.1];omega

theorem aux (u v w : ℕ) (e : 65536*(6561*w+126465)<3*u)
    (g : 4096*(3*v+1)≤6561*w+7681) : 2^28*(v+10)<u := by
  have j : 4096*(3*(v+10))≤6561*w+126465 := by omega
  have t := (Nat.mul_le_mul_left _ j).trans_lt e
  rw [←mul_assoc 65536,mul_left_comm] at t
  exact Nat.lt_of_mul_lt_mul_left t

theorem regular (m : CodexBNudoCorto.Nudo r s x y) (a : apto r=true) :
    Banda 28 (CodexBNudoCorto.h r) x y (techo r) := by
  refine ⟨uno m.2.2.2 (CodexBPasoVeintiocho.pasos (cinco m.2.1.1) m).1,?_⟩
  have b : 65536*(6561*iterar 16 x+126465)<3^(peso 16 r+8)*(x+techo r) := by
    rw [techo];split
    · rename_i e
      have g := cinco_cerca (x:=x) (by have := m.1.2;omega)
      have k : peso 16 x=peso 16 r := by rw [origen m.1,CodexBArranque.traslada _ le_rfl]
      rwa [k] at g
    exact traslada m.1 a
  obtain ⟨j,t⟩ := m.2.2.1
  have q := constante m.2.1.1 j
  have f := m.2.2.2
  rw [show 28=16+12 by decide,sumar,t,V] at f
  rw [t,show peso 16 r+8=CodexBNudoCorto.h r+1 by rw [CodexBNudoCorto.h],
    pow_succ',mul_assoc 3] at b
  rw [f] at q
  exact aux _ _ _ b q

end CodexBDesfaseDiez
#print axioms CodexBDesfaseDiez.inferior
#print axioms CodexBDesfaseDiez.uno
#print axioms CodexBDesfaseDiez.constante
#print axioms CodexBDesfaseDiez.traslada
#print axioms CodexBDesfaseDiez.regular
