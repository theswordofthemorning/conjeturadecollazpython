import CodexBVRepetidas

/- Codex B · Dos V consecutivas que llegan a la V elegida en D pasos de T
   con peso común w. La pregunta débil ni siquiera exige que la elección
   sea ordenada. La respuesta afirmativa que construiremos sí lo es. -/
namespace CodexBDosCopias
open Salidas Reinicios CodexBTrazo CodexBPosicion CodexBFilasDescenso
open CodexBVRepetidas CodexBTamanoSocio
variable {D w i n j m B p : ℕ} {h : ℕ → ℕ}

def Par (D w n i : ℕ) :=
  Trazo D w (V i) (V n) ∧ Trazo D w (V (i+1)) (V n)

def Dos (D w : ℕ) := ∀ n, ∃ i, Par D w n i

theorem olvida (c : Copia 2 B D w p h) : Dos D w := by
  intro n
  exact ⟨h n,(c.sitio n 0 (by decide)).1.1,(c.sitio n 1 (by decide)).1.1⟩

theorem crecer (g : Trazo D w (V i) (V (4*n+2))) :
    Trazo (D+2) w (V i) (V n) := by
  have b : Trazo 2 0 (V (4*n+2)) (V n) := (nulo 2).mpr (by unfold V;omega)
  exact junta g b

theorem dos_mas (c : Dos D w) : Dos (D+2) w := by
  intro n
  obtain ⟨i,l,r⟩ := c (4*n+2)
  exact ⟨i,crecer l,crecer r⟩

theorem aumenta (c : Dos D w) (l : D≤m) (e : D%2=m%2) : Dos m w := by
  have k (z : ℕ) : Dos (D+2*z) w := by
    induction z with
    | zero => simpa using c
    | succ z ih =>
      rw [show D+2*(z+1)=D+2*z+2 by omega]
      exact dos_mas ih
  rw [show m=D+2*((m-D)/2) by omega]
  exact k _

theorem valor (c : Sitio D w 1 (V i) (V (4*n+2))) :
    Sitio (D+2) w 1 (V i) (V n) := by
  have v : V (4*n+2)=4*V n := by unfold V;omega
  have q := c.1.2
  have r := c.2
  rw [v] at q r
  refine ⟨⟨crecer c.1.1,by omega⟩,?_⟩
  rw [pow_add,mul_assoc]
  norm_num at *
  omega

theorem copia_mas (c : Copia 2 0 D w 1 h) : Copia 2 0 (D+2) w 1 (fun n=>h (4*n+2)) := by
  refine ⟨c.pos,fun n=>?_,fun n m l=>c.orden _ _ (by omega),?_,fun n i l=>valor (c.sitio _ _ l)⟩
  · have := c.arriba (4*n+2)
    omega
  · intro n j
    rw [show 4*(n+3^w*j)+2=4*n+2+3^w*(4*j) by ring,c.periodo,pow_add]
    ring

def Ordenada (D w : ℕ) := ∃ h, Copia 2 0 D w 1 h

theorem amplia (c : Ordenada D w) (l : D≤m) (e : D%2=m%2) : Ordenada m w := by
  have k (z : ℕ) : Ordenada (D+2*z) w := by
    induction z with
    | zero => simpa using c
    | succ z ih =>
      obtain ⟨f,r⟩ := ih
      rw [show D+2*(z+1)=D+2*z+2 by omega]
      exact ⟨_,copia_mas r⟩
  rw [show m=D+2*((m-D)/2) by omega]
  exact k _

theorem alza (c : Sitio D w 1 (V i) (V n)) (l : 2*w+1<D) (k : ℕ) :
    Sitio D w 1 (V (i+2^D*k)) (V (n+3^w*k)) := by
  have a : V (i+2^D*k)=V i+2^D*(6*k) := by unfold V;ring
  have b : V (n+3^w*k)=V n+3^w*(6*k) := by unfold V;ring
  rw [a,b]
  have q := alzar D (V i) (6*k)
  rw [c.1.1.1,c.1.1.2] at q
  refine ⟨cae (by unfold V;omega) q l,?_⟩
  have v := Nat.add_lt_add_right c.2 (2^1*(2^D*(3^w*(6*k))))
  convert v using 1 <;> ring

def Bien (D w n i : ℕ) := Sitio D w 1 (V i) (V n) ∧ Sitio D w 1 (V (i+1)) (V n)

def verifica (D w : ℕ) : ℕ → List ℕ → Bool
  | _,[]=>true
  | n,i::t=>decide (Trazo D w (V i) (V n)) && decide (Trazo D w (V (i+1)) (V n))
    && decide (2*(2^D*V n)<2*(3^w*V i)+2^D) && verifica D w (n+1) t

theorem bien (l : 2*w+1<D) (g : Trazo D w (V i) (V n))
    (a : 2*(2^D*V n)<2*(3^w*V i)+2^D) : Sitio D w 1 (V i) (V n) :=
  ⟨cae (by unfold V;omega) g l,a⟩

theorem valida {s : List ℕ} (l : 2*w+1<D) (g : verifica D w n s=true) :
    ∀ j<s.length, Bien D w (n+j) (s[j]?.getD 0) := by
  induction s generalizing n with
  | nil => simp
  | cons i t ih =>
    simp only [verifica,Bool.and_eq_true,decide_eq_true_eq] at g
    intro j a
    cases j with
    | zero =>
      simp only [Nat.add_zero,List.getElem?_cons_zero,Option.getD_some]
      have u : V i ≤ V (i+1) := by unfold V;omega
      exact ⟨bien l g.1.1.1 g.1.2,bien l g.1.1.2 (lt_of_lt_of_le g.1.2
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ u)) _))⟩
    | succ j =>
      rw [show n+j.succ=n+1+j by omega]
      exact ih g.2 j (Nat.lt_of_succ_lt_succ a)

def aplica (D w : ℕ) (s : List ℕ) (n : ℕ) :=
  (s[n%3^w]?.getD 0)+2^D*(n/3^w)

theorem tabla {s : List ℕ} (l : 2*w+1<D) (a : s.length=3^w) (g : verifica D w 0 s=true) :
    Copia 2 0 D w 1 (aplica D w s) := by
  have u : 0<3^w := by positivity
  have e (n i : ℕ) (p : i<2) : Sitio D w 1 (V (aplica D w s n+i)) (V n) := by
    have j := valida l g (n%3^w) (by rw [a];exact Nat.mod_lt n u)
    rw [zero_add] at j
    have t : Sitio D w 1 (V (s[n%3^w]?.getD 0+i)) (V (n%3^w)) := by
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact j.1
      · exact j.2
    have k := alza t l (n/3^w)
    rw [Nat.mod_add_div,add_right_comm _ i] at k
    exact k
  refine ⟨by decide,?_,?_,?_,e⟩
  · intro n
    have := (e n 0 (by decide)).1.2
    unfold V at this
    norm_num at this
    omega
  · intro n m t
    have := orden (e n 1 (by decide)) (e m 0 (by decide)) (by unfold V;omega)
    unfold V at this
    omega
  · intro n j
    unfold aplica
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ u]
    ring

end CodexBDosCopias
#print axioms CodexBDosCopias.aumenta
#print axioms CodexBDosCopias.amplia
#print axioms CodexBDosCopias.tabla
