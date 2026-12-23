import CodexBDeUnaRonda
import CodexBUmbralDeVentanas

/- Codex B · Sólo pedimos relevos en los padres cuyo prefijo
   tiene peso 11 o 12, entre las fechas 16 y 16+d. -/
namespace CodexBPuestoLigero
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero en)
open CodexBFranjasTernarias (ronda)
open CodexBDeUnaRonda (tres camino)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes

def ligero (w : ℕ) := viajero w ∧ peso 16 (w%589824)≤12
def puesto (d z : ℕ) := ∃ w, ligero w ∧ ∃ i≤d, iterar (16+i) w=z
def vale (M d x : ℕ) := ∀ z, x.testBit (z%M)=true → puesto d z

variable {a b K M d i x z : ℕ}

theorem amplia (u : puesto d z) : puesto (d+1) z := by
  obtain ⟨w,p,i,h,f⟩ := u
  exact ⟨w,p,i,by omega,f⟩

theorem paso (u : puesto d z) : puesto (d+1) (T z) := by
  obtain ⟨w,p,i,h,f⟩ := u
  refine ⟨w,p,i+1,by omega,?_⟩
  rw [←Nat.add_assoc,sumar,f,iterar,iterar]

theorem par (u : puesto d (2*z)) : puesto (d+1) z := by
  have f := paso u
  rwa [show T (2*z)=z by rw [T,ite_eq_left (by omega)];omega] at f

theorem impar (l : z%3=2) (u : puesto d ((2*z-1)/3)) : puesto (d+1) z := by
  have f := paso u
  rwa [show T ((2*z-1)/3)=z by rw [T,ite_eq_right (by omega)];omega] at f

theorem es_impar (l : 0<K) (h : (2*z)%(3*K)=3*i+1) : z%3=2 ∧ ((2*z-1)/3)%K = i := by
  have v := Nat.mod_add_div (2*z) (3*K)
  have k := Nat.mod_lt (2*z) (show 0<3*K by omega)
  rw [h, mul_assoc] at v
  have q : (2*z-1)/3 = i+K*(2*z/(3*K)) := by omega
  exact ⟨by omega,by rw [q,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]⟩

theorem junta (l : 0<K) (p : x.testBit (z%K)=true ∧
    x.testBit (K+z%K)=true ∧ x.testBit (2*K+z%K)=true) :
    x.testBit (z%(3*K))=true := by
  let r := z%(3*K)
  have a : r<3*K := Nat.mod_lt _ (by omega)
  have b : r%K=z%K := Nat.mod_mul_left_mod _ _ _
  have u := Nat.mod_add_div r K
  have v : r/K<3 := (Nat.div_lt_iff_lt_mul l).mpr a
  rw [b] at u
  change x.testBit r=true
  have w := Nat.zero_le (r/K)
  rcases (show r/K=0 ∨ r/K=1 ∨ r/K=2 by omega) with e|e|e
  · rw [e,mul_zero] at u
    rw [show r=z%K by omega];exact p.1
  · rw [e,mul_one] at u
    rw [show r=K+z%K by omega];exact p.2.1
  rw [e] at u
  rw [show r=2*K+z%K by omega];exact p.2.2

theorem correcta (l : 0<K) (s : 3*K≤2^a) (u : K≤2^b) (h : vale (3*K) d x) :
    vale (3*K) (d+1) (ronda a b K x) := by
  intro z e
  have r := camino s u e
  rw [Nat.mul_mod_mod] at r
  rcases r with g|g|⟨i,f,t⟩
  · exact amplia (h _ g)
  · exact par (h _ g)
  obtain ⟨m,n⟩ := es_impar l f
  apply impar m
  apply h
  apply junta l
  rw [n]
  exact t

end CodexBPuestoLigero
#print axioms CodexBPuestoLigero.correcta
