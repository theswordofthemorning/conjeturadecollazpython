import CodexBFilaInfinita

/- Codex B · Criterio de primera V común. Las dos fechas pueden
   elegirse por separado. En la fila cero se comprueba que el
   destino no tiene un retorno corto. -/
namespace CodexBFilaInfinita
open Salidas Reinicios IgualdadIdentitaria CodexBArbolLevantado
open CodexBUltimaUve CodexBBrechaRelativa
attribute [local irreducible] T iterar peso camino
variable {x y r s t v z w k H i j n : ℕ}

def SinVuelta (v H : ℕ) := ∀ a, 0<a → a≤H → camino a v≠v

def retorno (v : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | a+1,u => let q := IgualdadIdentitaria.paso u
             q == v || retorno v a q

theorem sin_retorno {u : ℕ} (h : retorno v H u=false) (p : 0 < i) (b : i≤H) :
    camino i u≠v := by
  induction H generalizing u i with
  | zero => omega
  | succ H ih =>
    rw [retorno,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
    cases i with
    | zero => omega
    | succ i =>
      rw [CodexBBrazosAfines.inicio]
      by_cases g : i=0
      · rw [g,camino];exact h.1
      exact ih h.2 (by omega) (by omega)

theorem propaga (b : i≤H) (e : camino i x=camino i y) : camino H x=camino H y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [camino_suma,camino_suma,e]

theorem retorno_necesario (p : camino H x=v) (q : camino H y=v)
    (l : i<j) (b : j≤H) (g : camino i x=camino j y) : ¬SinVuelta v H := by
  intro a
  apply a (j-i) (by omega) (by omega)
  calc
    _ = camino (H+(j-i)) y := by rw [camino_suma,q]
    _ = camino (j+(H-i)) y := by rw [show H+(j-i)=j+(H-i) by omega]
    _ = camino (i+(H-i)) x := by rw [camino_suma,camino_suma,g]
    _ = v := by rw [Nat.add_sub_of_le (by omega),p]

theorem empareja (p : camino H x=v) (q : camino H y=v) (s : SinVuelta v H)
    (a : i≤H) (b : j≤H) (g : camino i x=camino j y) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (retorno_necesario p q l b g s).elim
  · exact l
  exact (retorno_necesario q p l a g.symm s).elim

theorem origen_eq (p : Base k t z w r) (n : ℕ) :
    origen k t n r=eleva (w+2) n (589824*t+r) (16+k) := by
  rw [expresa,eleva,salto,p.2,show w+2-w=2 by omega]
  rfl

theorem conjunta (p : Base k t z w r) (q : Base k t z w s)
    (v : w+2≤4096) (u : z%3=2) (l : SinVuelta (2*z) (15+k+w))
    (a : i≤15+k+w) (b : j≤15+k+w)
    (g : camino i (origen k t n r)=camino j (origen k t n s)) :
    i=j ∧ camino i (589824*t+r)=camino j (589824*t+s) := by
  by_cases hn : n=0
  · have e := (uve p u 0).1
    have f := (uve q u 0).1
    rw [hn] at g
    simp only [expresa,destino,mul_zero,add_zero] at e f g
    exact ⟨empareja e f l a b g,g⟩
  have d : Nodo z (w+2) (589824*t+r) (16+k) := ⟨p.1,by rw [p.2];omega⟩
  have e : Nodo z (w+2) (589824*t+s) (16+k) := ⟨q.1,by rw [q.2];omega⟩
  rw [origen_eq p,origen_eq q] at g
  obtain ⟨f,h⟩ := CodexBPrefijosDeForma.fecha (verificada v) d e
    (by rw [altura,p.2];omega) (by rw [altura,q.2];omega) (Nat.pos_of_ne_zero hn) g
  rw [altura,altura,p.2,q.2] at f
  exact ⟨by omega,by simpa only [eleva,mul_zero,add_zero] using h 0⟩

def Primera (k t w r s : ℕ) := ∀ n, ∀ i≤15+k+w, ∀ j≤15+k+w,
  camino i (origen k t n r)=camino j (origen k t n s) → i=15+k+w ∧ j=15+k+w

theorem primera (p : Base k t z w r) (q : Base k t z w s)
    (v : w+2≤4096) (u : z%3=2) (l : retorno (2*z) (15+k+w) (2*z)=false)
    (m : camino (14+k+w) (589824*t+r)≠camino (14+k+w) (589824*t+s)) :
    Primera k t w r s := by
  intro n i a j b g
  have h : SinVuelta (2*z) (15+k+w) := fun _ i j=>sin_retorno l i j
  obtain ⟨rfl,e⟩ := conjunta p q v u h a b g
  by_cases d : i≤14+k+w
  · exact (m (propaga d e)).elim
  omega

end CodexBFilaInfinita
#print axioms CodexBFilaInfinita.empareja
#print axioms CodexBFilaInfinita.conjunta
#print axioms CodexBFilaInfinita.primera
