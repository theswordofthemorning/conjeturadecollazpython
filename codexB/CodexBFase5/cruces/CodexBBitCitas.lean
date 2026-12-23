import CodexBCuentaCitas
import CodexBRepartoBinomial

/- Codex B · La esquina (D,0) sola detecta el módulo binario,
   incluso reducida a la pregunta de si hay alguien. -/
namespace CodexBBitCitas
open Salidas Reinicios Finset CodexBCuentaCitas CodexBBiyectaCita
attribute [local irreducible] T iterar peso
variable {D u M x k : ℕ}

def Repite (f : ℕ → ℕ) (M : ℕ) := ∀ x, 0<x → f x=f (x+M)
def ultima (D x : ℕ) := #(antes x D 0)

theorem multiplo {f : ℕ → ℕ} (g : Repite f M) (n : ℕ) : Repite f (M*n) := by
  induction n with
  | zero => intro x _;simp
  | succ n ih =>
    intro x a
    rw [mul_add,mul_one,←add_assoc]
    exact (ih x a).trans (g _ (by omega))

theorem quita {f : ℕ → ℕ} {y : ℕ} (p : 1<y) (a : 0<M)
    (g : Repite f M) (h : ¬y^(D+1)∣M) :
    ∃ u, 0<u ∧ ¬y∣u ∧ Repite f (y^D*u) := by
  obtain ⟨k,u,b,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd a.ne' y (by omega)
  have l : k≤D := by
    by_contra! r
    exact h (by rw [e];exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow y (by omega)) _)
  have t := multiplo g (y^(D-k))
  rw [e,mul_right_comm,←pow_add,Nat.add_sub_of_le l] at t
  exact ⟨u,Nat.pos_of_ne_zero (fun s=>b (by rw [s];exact dvd_zero _)),b,t⟩

theorem impar (D k : ℕ) : 3^k≠2^(D+1) := by
  have a := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=k))
  rw [pow_succ];omega

theorem corte (D : ℕ) :
    ∃ k, k≤D ∧ 3^k<2^(D+1) ∧ 2^(D+1)<3^(k+1) := by
  let k := Nat.log 3 (2^(D+1))
  have t : 3^k<2^(D+1) := lt_of_le_of_ne (Nat.pow_log_le_self 3 (by positivity)) (impar _ _)
  refine ⟨k,?_,t,Nat.lt_pow_succ_log_self (by decide) _⟩
  by_contra! b
  have e := Nat.pow_le_pow_right (by decide : 0<3) (show D+1≤k by omega)
  have r := Nat.pow_lt_pow_left (by decide : 2<3) (by omega : D+1≠0)
  omega

theorem realiza (h : k≤D) : ∃ x, 0<x ∧ peso D x=k := by
  by_contra! v
  have a := CodexBRepartoBinomial.distribucion (by decide : Odd (1:ℕ)) D 1 k
  have t := Nat.choose_pos h
  unfold CodexBRepartoBinomial.suma at a
  rw [sum_eq_zero (fun t _=>ite_eq_right (v _ (by omega)))] at a
  omega

theorem entrada (a : 0<x) (D : ℕ) :
    ultima (D+1) x=if 3^peso (D+1) x<2^(D+1) then 1 else 0 := by
  have e (y : ℕ) : y∈antes x (D+1) 0 ↔ y=iterar (D+1) x ∧ 3^peso (D+1) x<2^(D+1) := by
    have t := BasesPadres.positivo (D+1) x a
    have v := impar D (peso (D+1) x)
    rw [mem_antes,Gana,CodexBPrecioTecho.Mejora,iterar,peso,pow_zero,pow_zero,mul_one,one_mul]
    omega
  unfold ultima
  split
  · rename_i h
    rw [show antes x (D+1) 0={iterar (D+1) x} by ext;simp [e,h],card_singleton]
  rename_i h
  rw [show antes x (D+1) 0=∅ by ext;simp [e,h],card_empty]

theorem cambia (x : ℕ) (b : ¬2∣u) (D : ℕ) :
    (peso (D+1) x=peso D x ∧ peso (D+1) (x+2^D*u)=peso D x+1) ∨
    (peso (D+1) x=peso D x+1 ∧ peso (D+1) (x+2^D*u)=peso D x) := by
  have q : Odd u := Nat.odd_iff.mpr (by omega)
  have v := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=peso D x)).mul q)
  rw [CodexBImparesDistintos.peso_uno,CodexBImparesDistintos.peso_uno,
    (alzar _ _ _).1,(alzar _ _ _).2,Nat.add_mod _ (3^_*u),v]
  omega

theorem minimo (D M : ℕ) : Repite (ultima D) M ↔ 2^D∣M := by
  cases D with
  | zero =>
    simp only [pow_zero,one_dvd,iff_true]
    intro x a
    have e (v : ℕ) : antes v 0 0=∅ := by
      ext y
      simp [mem_antes,Gana,iterar,CodexBPrecioTecho.Mejora,peso]
      omega
    simp [ultima,e]
  | succ D =>
    constructor
    · intro g
      by_contra h
      obtain ⟨u,_,b,t⟩ := quita (by decide : 1<2)
        (Nat.pos_of_ne_zero (fun v=>h (by rw [v];exact dvd_zero _))) g h
      obtain ⟨k,c,l,r⟩ := corte D
      obtain ⟨x,a,v⟩ := realiza c
      have f := t _ a
      rw [entrada a,entrada (by omega)] at f
      rcases cambia x b D with ⟨j,m⟩|⟨j,m⟩ <;>
        rw [j,m,v] at f <;> simp [l,r.not_gt] at f
    rintro ⟨u,rfl⟩ x a
    rw [entrada a,entrada (by omega),(alzar _ _ _).2]

end CodexBBitCitas
#print axioms CodexBBitCitas.corte
#print axioms CodexBBitCitas.realiza
#print axioms CodexBBitCitas.entrada
#print axioms CodexBBitCitas.cambia
#print axioms CodexBBitCitas.minimo

