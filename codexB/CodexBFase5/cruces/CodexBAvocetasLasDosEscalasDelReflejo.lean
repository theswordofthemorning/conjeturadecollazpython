import CodexBAvocetasLasAlturasDePocoCrecimiento

/- Codex B · R1104 · Avocetas. Las potencias en los dos extremos de cualquier segmento se comparan sin divisiones. La distancia transportada está entre uno y su término principal. -/
namespace CodexBAvocetasLasDosEscalasDelReflejo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasReflejo (menos retro vivo simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasDosRazones (pocos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta
variable {a b c d e h i j k l m n p q r s t u v w x y z H W L M N P : ℕ}

def escala (d k : ℕ) := 3^cuenta d k

theorem pos (d k : ℕ) : 0<escala d k := by unfold escala;positivity

theorem tope (d k : ℕ) : cuenta d k≤d := by
  induction d generalizing k with
  | zero => simp [cuenta]
  | succ d ih =>
    rw [cuenta]
    have := ih (menos k)
    omega

theorem sube (b : a≤d) (k : ℕ) : escala a k∣escala d k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le b
  unfold escala
  rw [(partir ..).2,pow_add]
  exact dvd_mul_right ..

theorem techo (d k : ℕ) : escala d k≤2^d*2^d := by
  rw [←mul_pow]
  exact (Nat.pow_le_pow_right (by decide : 0<3) (tope d k)).trans
    (Nat.pow_le_pow_left (by decide) d)

theorem cae (d k : ℕ) : 2^d*retro d k≤escala d k*k := by
  induction d generalizing k with
  | zero => simp [escala,cuenta,retro]
  | succ d ih =>
    have f : 2*menos k≤3^(k%2)*k := by
      rcases Nat.mod_two_eq_zero_or_one k with e|e <;> simp [menos,e] <;> omega
    rw [pow_succ',mul_assoc,retro]
    apply le_trans (Nat.mul_le_mul_left 2 (ih _))
    rw [mul_left_comm]
    apply le_trans (Nat.mul_le_mul_left _ f)
    unfold escala
    rw [cuenta,pow_add]
    exact le_of_eq (by ring)

theorem suelo (h : 0<k) (d : ℕ) : 2^d≤escala d k*k :=
  (Nat.le_mul_of_pos_right _ (vivo h d)).trans (cae ..)

theorem mitad (a : 2*k≤2^d) : 2*retro d k≤escala d k := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^d)
  calc
    _ = 2*(2^d*retro d k) := by ring
    _ ≤ 2*(escala d k*k) := Nat.mul_le_mul_left _ (cae ..)
    _ = 2*k*escala d k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ a

end CodexBAvocetasLasDosEscalasDelReflejo
#print axioms CodexBAvocetasLasDosEscalasDelReflejo.pos
#print axioms CodexBAvocetasLasDosEscalasDelReflejo.tope
#print axioms CodexBAvocetasLasDosEscalasDelReflejo.sube
#print axioms CodexBAvocetasLasDosEscalasDelReflejo.techo
#print axioms CodexBAvocetasLasDosEscalasDelReflejo.cae
#print axioms CodexBAvocetasLasDosEscalasDelReflejo.suelo
#print axioms CodexBAvocetasLasDosEscalasDelReflejo.mitad
