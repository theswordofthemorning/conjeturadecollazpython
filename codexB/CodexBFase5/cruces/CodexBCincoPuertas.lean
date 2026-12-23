import CodexBNudoDeV

/- Codex B · Cinco sufijos de doce pasos. La última entrada es
   par y la salida tiene los tres tritos fijados por el padre meta.
   El superávit del prefijo de 16 pasos basta para todo el sufijo. -/
namespace CodexBCincoPuertas
open Salidas Reinicios CodexBArranque CodexBPadresAltos CodexBUltimoBrazo CodexBNudoDeV
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s x q i j : ℕ}

def puerta (s : ℕ) :=
  if s%9=0 then 3455 else if s%9=1 then 1215 else if s%9=3 then 2719
  else if s%9=6 then 1983 else 1951

def validaPuerta (q a : ℕ) :=
  q<4096 ∧ peso 12 q=8 ∧ iterar 11 q%2=0 ∧ iterar 12 q%27=a ∧ bueno 12 q 2 1=true
instance (q a : ℕ) : Decidable (validaPuerta q a) := by unfold validaPuerta;infer_instance

theorem cinco (p : Padre s) : validaPuerta (puerta s) (V s%27) := by
  have f : V s%27=3*(s%9)+1 := by rw [V];omega
  rw [f]
  rcases (rasgo (todas p)).2.1 with h|h|h|h|h <;> rw [puerta,h] <;> decide +kernel

theorem ancho (p : En r x) : 11≤peso 16 r ∧ peso 16 r≤16 := by
  refine ⟨?_,CodexBTrazo.cota _ _⟩
  by_contra! h
  have l := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : peso 16 r≤10)
  have e := (rasgo (todas p.1)).2.2.2
  omega

theorem levanta (p : validaPuerta q (V s%27)) (j : ℕ) :
    iterar 12 (q+4096*j)=iterar 12 q+6561*j ∧ peso 12 (q+4096*j)=8 ∧
    iterar 11 (q+4096*j)%2=0 := by
  have h := alzar 12 q j
  rw [p.2.1] at h
  refine ⟨h.1,h.2,?_⟩
  rw [show q+4096*j=q+2^11*(2*j) by ring,(alzar _ _ _).1,mul_left_comm,
    Nat.add_mul_mod_self_left]
  exact p.2.2.1

theorem alto (p : validaPuerta q (V s%27)) (h : 2*x<q+4096*j)
    (l : 0 < i) (b : i≤12) : x < iterar i (q+4096*j) := by
  have a := (valida p.2.2.2.2).1 i l b
  have e : peso i (q+4096*j)=peso i q := by
    rw [show q+4096*j=q+2^i*(2^(12-i)*j) by
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le b];rfl,(alzar _ _ _).2]
  have c := BasesPadres.cota i (q+4096*j)
  rw [e] at c
  apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
  have f := Nat.mul_lt_mul_of_pos_left h (by positivity : 0<3^peso i q)
  rw [one_mul,mul_comm 2] at a
  rw [←mul_assoc] at f
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ a.le) (f.trans_le c)

end CodexBCincoPuertas
#print axioms CodexBCincoPuertas.cinco
#print axioms CodexBCincoPuertas.ancho
#print axioms CodexBCincoPuertas.levanta
#print axioms CodexBCincoPuertas.alto
