import CodexBCopiaOrdenada

/- Codex B · Sustituir cada V por N V consecutivas. Se conserva el orden
   de la lista completa y se puede repetir la misma selección. -/
namespace CodexBVRepetidas
open Salidas Reinicios CodexBTrazo CodexBFilasEnteras CodexBPosicion
open CodexBCopiaOrdenada CodexBTamanoSocio IgualdadIdentitaria
variable {D w p B N i n m z r k : ℕ} {h : ℕ → ℕ}

def V (n : ℕ) := 6*n+4

structure Copia (N B D w p : ℕ) (h : ℕ → ℕ) : Prop where
  pos : 0<N
  arriba : ∀ n, B<h n ∧ n<h n
  orden : ∀ n m, n<m → h n+N ≤ h m
  periodo : ∀ n j, h (n+3^w*j)=h n+2^D*j
  sitio : ∀ n i, i<N → Sitio D w p (V (h n+i)) (V n)

theorem realiza (l : 0<N) : ∃ W, 0<W ∧ ∀ w≥W, ∀ B p,
    ∃ H, ∀ D≥H, ∃ h, Copia N B D w p h := by
  obtain ⟨W,c,g⟩ := construye (by decide : 0<6) (N-1)
  refine ⟨W,c,fun w b B p=>?_⟩
  obtain ⟨H,f⟩ := g w b B p
  refine ⟨H,fun D t=>?_⟩
  obtain ⟨a,s⟩ := f D t
  have u (n : ℕ) : V n%3≠0 := by unfold V;omega
  have v (n i : ℕ) (j : i<N) : Sitio D w p (V (a (V n)+i)) (V n) := by
    have q := (s.2 _ (u n)).2 i (by omega) 4 (by decide)
    unfold V at *
    rw [add_comm 4] at q
    exact q
  refine ⟨fun n=>a (V n),l,?_,?_,?_,v⟩
  · intro n
    refine ⟨(s.2 _ (u n)).1,?_⟩
    have x := (v n 0 l).1.2
    have y := Nat.le_mul_of_pos_left (V n) (by positivity : 0<2^p)
    unfold V at *
    omega
  · intro n m k
    have e := separados s (u n) (u m) (by unfold V;omega) (by decide)
    omega
  · intro n j
    exact (congrArg a (show V (n+3^w*j)=V n+periodo 6 w*j by
      unfold V periodo;ring)).trans (s.1 _ _)

def indice (N : ℕ) (h : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,z=>z
  | k+1,z=>h (indice N h k (z/N))+z%N

theorem estricto (c : Copia N B D w p h) (k : ℕ) : StrictMono (indice N h k) := by
  induction k with
  | zero => exact fun _ _ a=>a
  | succ k ih =>
    intro i j e
    rw [indice,indice]
    have l : i/N≤j/N := Nat.div_le_div_right e.le
    rcases l.eq_or_lt with u|u
    · have a := Nat.mod_add_div i N
      have b := Nat.mod_add_div j N
      rw [u] at a ⊢
      omega
    · have := c.orden _ _ (ih u)
      have := Nat.mod_lt i c.pos
      omega

theorem reloj (c : Copia N B D w p h) (k z : ℕ) :
    Trazo (D*k) (w*k) (V (indice N h k z)) (V (z/N^k)) := by
  induction k generalizing z with
  | zero => simp [Trazo,indice,iterar,peso]
  | succ k ih =>
    rw [indice,Nat.mul_succ,Nat.mul_succ,add_comm (D*k),add_comm (w*k),
        pow_succ',← Nat.div_div_eq_div_mul]
    exact junta (c.sitio _ _ (Nat.mod_lt z c.pos)).1.1 (ih _)

theorem posicion (c : Copia N B D w p h) (l : i<N^k) (n : ℕ) :
    Trazo (D*k) (w*k) (V (indice N h k (i+N^k*n))) (V n) := by
  have g := reloj c k (i+N^k*n)
  rw [Nat.add_mul_div_left _ _ (by have := c.pos;positivity),Nat.div_eq_of_lt l,zero_add] at g
  exact g

theorem tabla (c : Copia N B D w p h) (k z j : ℕ) :
    indice N h k (z+N^k*(3^(w*k)*j))=indice N h k z + 2^(D*k)*j := by
  induction k generalizing z j with
  | zero => simp [indice]
  | succ k ih =>
    have e : N^(k+1)*(3^(w*(k+1))*j)=N*(N^k*(3^(w*k)*(3^w*j))) := by
      rw [pow_succ,mul_add,mul_one,pow_add];ring
    rw [e,indice,indice,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ c.pos,ih,
      show 2^(D*k)*(3^w*j)=3^w*(2^(D*k)*j) by ring,c.periodo,Nat.mul_succ D,pow_add]
    ring

end CodexBVRepetidas
#print axioms CodexBVRepetidas.realiza
#print axioms CodexBVRepetidas.estricto
#print axioms CodexBVRepetidas.reloj
#print axioms CodexBVRepetidas.posicion
#print axioms CodexBVRepetidas.tabla
