import CodexBHuecosBinomiales

/- Codex B · Dos maneras de aprovechar un borde de GAO.
   El borde ordinario cambia el término constante en uno.
   El borde 2v,2v+1 cambia la pendiente en un factor tres. -/
namespace CodexBGaoPorTres
open Salidas Reinicios Finset CodexBPendientesImpares CodexBHuecosBinomiales
open CodexBGaoEnBloque CodexBCuentaBloques CodexBMismoPaso
attribute [local irreducible] T iterar peso
variable {x y z a b c n D : ℕ}

def errores (D x a y b : ℕ) :=
  (range (2^D)).filter fun r=>¬Une D x a y b r

def E (D x a y b : ℕ) := #(errores D x a y b)
noncomputable def F (D : ℕ) := #(fallos D)

theorem total (D x a y b : ℕ) :
    E D x a y b+#(CodexBHuecosBinomiales.bien D x a y b)=2^D := by
  rw [E,errores,CodexBHuecosBinomiales.bien,add_comm,card_filter_add_card_filter_not,card_range]

theorem simetria (D x a y b : ℕ) : E D x a y b=E D y b x a := by
  unfold E errores
  congr 1
  ext i
  rw [mem_filter,mem_filter,Une,Une,eq_comm]

theorem triangulo (D x a y b z c : ℕ) : E D x a z c≤E D x a y b+E D y b z c := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro r h
  obtain ⟨l,g⟩ := mem_filter.mp h
  by_cases v : Une D x a y b r
  · exact mem_union_right _ (mem_filter.mpr ⟨l,fun f=>g (Eq.trans v f)⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨l,v⟩)

theorem indice (p : Odd a) (l : n<2^D) {m : ℕ} (r : m<2^D)
    (g : x+a*n ≡ x+a*m [MOD 2^D]) : n=m :=
  (Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr p).pow_left D)
    (Nat.ModEq.add_left_cancel' x g)).eq_of_lt_of_lt l r

theorem borde (p : Odd a) (D x : ℕ) : E D x a (x+1) a≤F D := by
  apply card_le_card_of_injOn (fun n=>(x+a*n)%2^D)
  · intro n h
    obtain ⟨_,g⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
    intro s
    have v : Acierto D ((x+a*n)%2^D) := (mem_filter.mp s).2
    have t := sube v
    apply g
    rw [Une,add_right_comm x 1,forma,forma,t.1,t.2]
  intro n h m g e
  exact indice p (mem_range.mp (mem_filter.mp h).1) (mem_range.mp (mem_filter.mp g).1) e

theorem vecino (v D : ℕ) (g : Igual (D+1) (2*v) (2*v+1)) :
    iterar D v=iterar D (3*v+2) ∧ peso D v=1+peso D (3*v+2) := by
  rw [Igual,iterar,iterar,peso,peso,show T (2*v)=v by rw [T];split <;> omega,
    show T (2*v+1)=3*v+2 by rw [T];split <;> omega,
    show (2*v)%2=0 by omega,show (2*v+1)%2=1 by omega,zero_add] at g
  exact g

theorem triple (p : Odd a) (D x : ℕ) : E D x a (3*x+2) (3*a)≤F (D+1) := by
  apply card_le_card_of_injOn (fun n=>(2*(x+a*n))%2^(D+1))
  · intro n h
    obtain ⟨_,g⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
    intro s
    have v : Acierto (D+1) (2*(x+a*n)%2^(D+1)) := (mem_filter.mp s).2
    obtain ⟨e,r⟩ := vecino _ _ (sube v)
    apply g
    rw [Une,show 3*x+2+3*a*n=3*(x+a*n)+2 by ring,forma,forma,e,r,pow_add,pow_one]
    exact Prod.ext rfl (by dsimp;ring)
  intro n h m g e
  have u : 2*(x+a*n) ≡ 2*(x+a*m) [MOD 2*2^D] := by rw [←pow_succ'];exact e
  exact indice p (mem_range.mp (mem_filter.mp h).1) (mem_range.mp (mem_filter.mp g).1)
    (Nat.ModEq.mul_left_cancel' (by decide) u)

end CodexBGaoPorTres
#print axioms CodexBGaoPorTres.total
#print axioms CodexBGaoPorTres.triangulo
#print axioms CodexBGaoPorTres.borde
#print axioms CodexBGaoPorTres.vecino
#print axioms CodexBGaoPorTres.triple

