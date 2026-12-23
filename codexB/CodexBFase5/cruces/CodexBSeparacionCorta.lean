import CodexBDesfaseDiez

/- Codex B · Si hay dos entradas muy cercanas, las cinco puertas
   exigen el mismo resto tras 16 pasos. Se comprueba primero
   módulo 32 y se resuelve aparte una sola cabecera. -/
namespace CodexBSeparacionCorta
open Salidas Reinicios CodexBArranque CodexBNudoDeV CodexBCincoPuertas
open CodexBDesfaseDiez CodexBDosPasosCortos
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y r s d t a b : ℕ}

def temprana (r : ℕ) := r%65536=47871 ∨ r%65536=53759
instance (r : ℕ) : Decidable (temprana r) := by unfold temprana;infer_instance

def puerta16 (x : ℕ) :=
  iterar 16 x%4096=3455 ∨ iterar 16 x%4096=1215 ∨ iterar 16 x%4096=2719 ∨
  iterar 16 x%4096=1983 ∨ iterar 16 x%4096=1951

def entra (r x : ℕ) := temprana r ∨ puerta16 x

def difiere (r d : ℕ) :=
  (3^peso 16 (r+d)*(iterar 16 r+1))%32≠(3^peso 16 r*(iterar 16 (r+d)+1))%32
instance (r d : ℕ) : Decidable (difiere r d) := by unfold difiere;infer_instance

def filtro (r d : ℕ) := decide (r%65536=47867 ∨ bueno 16 (r+d) 1 1≠true ∨
  (¬temprana r ∧ ¬temprana (r+d) ∧ ((r%65536=39655 ∧ d=8) ∨ difiere r d)))

def bien (r : ℕ) := filtro r 4 && filtro r 8

theorem entra28 (h : CodexBNudoCorto.Nudo r s x y) : entra r x := by
  obtain ⟨i,g⟩ := h.2.2.1
  have a : iterar 16 x%4096=puerta s%4096 := by rw [g,Nat.add_mul_mod_self_left]
  apply Or.inr
  rw [puerta16,a,puerta]
  split_ifs <;> decide

theorem treinta_y_dos (p : puerta16 x) : (iterar 16 x+1)%32=0 := by
  rw [puerta16] at p
  omega

theorem suma64 (a : x%65536=39655) : iterar 16 (x+8)=iterar 16 x+64 := by
  have m := alzar 16 39655 (x/65536)
  have n := alzar 16 39663 (x/65536)
  rw [show 39655+2^16*(x/65536)=x by omega,
    show iterar 16 39655=321580 by decide +kernel,
    show peso 16 39655=12 by decide +kernel] at m
  rw [show 39663+2^16*(x/65536)=x+8 by omega,
    show iterar 16 39663=321644 by decide +kernel,
    show peso 16 39663=12 by decide +kernel] at n
  omega

theorem singular (a : x%65536=39655) (p : puerta16 x) (q : puerta16 (x+8)) : False := by
  rw [puerta16,suma64 a] at q
  rw [puerta16] at p
  omega

theorem necesario (p : puerta16 (P r t)) (q : puerta16 (P (r+d) t)) :
    ¬difiere r d := by
  have tr (s : ℕ) : iterar 16 (P s t)=iterar 16 s+3^peso 16 s*(9*t) := by
    rw [show P s t=s+2^16*(9*t) by rw [P];ring,(alzar _ _ _).1]
  have h (a b c : ℕ) (e : (a+b*(9*t)+1)%32=0) :
      (c*(a+1)+c*b*(9*t))%32=0 := by
    rw [show c*(a+1)+c*b*(9*t)=c*(a+b*(9*t)+1) by ring,Nat.mul_mod,e];simp
  have g := treinta_y_dos p
  have j := treinta_y_dos q
  rw [tr] at g j
  have c := h _ _ (3^peso 16 (r+d)) g
  have e := h _ _ (3^peso 16 r) j
  rw [mul_comm (3^peso 16 (r+d)) (3^peso 16 r)] at c
  intro l
  exact l (Nat.ModEq.add_right_cancel' _ (show _ ≡ _ [MOD 32] from c.trans e.symm))

theorem cercano (p : En r x) (q : En (r+d) (x+d)) (h : filtro r d=true)
    (a : entra r x) (b : entra (r+d) (x+d)) : r%65536=47867 := by
  rw [filtro,decide_eq_true_eq] at h
  rcases h with h|h|⟨m,n,w⟩
  · exact h
  · have t := CodexBPadresAltos.todas q.1
    rw [marca,Bool.and_eq_true] at t
    exact (h t.2).elim
  have l := a.resolve_left m
  have u := b.resolve_left n
  rcases w with ⟨e,rfl⟩|w
  · exact (singular (by have := p.2;omega) l u).elim
  have j : x+d=P (r+d) (x/589824) := by have := origen p;rw [P] at this ⊢;omega
  rw [j] at u
  rw [origen p] at l
  exact (necesario l u w).elim

end CodexBSeparacionCorta
#print axioms CodexBSeparacionCorta.entra28
#print axioms CodexBSeparacionCorta.singular
#print axioms CodexBSeparacionCorta.necesario
#print axioms CodexBSeparacionCorta.cercano
