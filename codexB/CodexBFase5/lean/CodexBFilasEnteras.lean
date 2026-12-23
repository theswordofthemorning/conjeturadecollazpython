import CodexBBloqueFijo

/- Codex B · Todos los restos de una fila, y todas las filas que
   se pidan, a la misma fecha y con el mismo peso. Sirve para todo
   módulo positivo. Las filas pueden empezar tan lejos como se quiera. -/
namespace CodexBFilasEnteras
open Salidas Reinicios CodexBResiduoTrazo CodexBBloqueFijo CodexBTrazo
open CodexBTodoBloque CodexBTamanoSocio CodexBSincronia
variable {m t w d L y x B : ℕ}

def Filas (m L t d w y : ℕ) :=
  ∀ i≤L, ∀ r<m, Trazo d w (r+m*(t+i)) y

theorem coloca (u : 0<m) (p : m*B<x)
    (h : ∀ k≤m*(L+2), Trazo d w (x+k) y) :
    ∃ t>B, Filas m L t d w y := by
  let t := x/m+1
  have a := Nat.mod_add_div x m
  have b := Nat.mod_lt x u
  have c : m*t=m*(x/m)+m := by unfold t;ring
  have g : B<t := by
    by_contra! e
    have := Nat.mul_le_mul_left m e
    omega
  refine ⟨t,g,fun i l r k=>?_⟩
  have q := Nat.mul_le_mul_left m l
  have f : r+m*(t+i)=r+(m*t+m*i) := by ring
  have z : m*(L+2)=m*L+2*m := by ring
  obtain ⟨j,v⟩ := Nat.exists_eq_add_of_le (show x≤r+m*(t+i) by omega)
  rw [v]
  exact h j (by omega)

theorem todas (u : 0<m) (L : ℕ) : ∃ W, ∀ w≥W, ∃ H,
    ∀ d≥H, ∀ y, y%3≠0 → ∀ B, m*B<2^(d-2*w)*y → ∃ t>B, Filas m L t d w y := by
  obtain ⟨D,_,f⟩ := simultaneo 0 (m*(L+2))
  refine ⟨D+1,fun w g=>?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le g
  let w := D+1+n
  refine ⟨max (2*w) (D+2*3^(0+D)+4*n),fun d l y p B r=>?_⟩
  obtain ⟨x,_,_,a⟩ := f 0 n d (by omega) 0 (by decide) y p
  have q : Trazo d w x y := a 0 (by omega)
  have e := amplifica q (show 2*w+(d-2*w)≤d by omega)
  exact coloca u (r.trans_le e) a

theorem cada (u : 0<m) (p : 0<x) (L B : ℕ) :
    ∃ t>B, ∀ i≤L, ∀ r<m, Coinciden x (r+m*(t+i)) := by
  obtain ⟨w,H,f⟩ := fase p 0 0 (m*(L+2))
  let d := max H (2*w+m*B)
  obtain ⟨z,_,_,l,h⟩ := f d (le_max_left _ _) 0 (by decide)
  have q : m*B≤d-2*w := by unfold d;omega
  have := Nat.lt_two_pow_self (n:=d-2*w)
  obtain ⟨t,s,g⟩ := coloca u (by omega : m*B<z) h
  exact ⟨t,s,fun i a r b=>⟨d,(g i a r b).1.symm⟩⟩

end CodexBFilasEnteras

#print axioms CodexBFilasEnteras.todas
#print axioms CodexBFilasEnteras.cada

