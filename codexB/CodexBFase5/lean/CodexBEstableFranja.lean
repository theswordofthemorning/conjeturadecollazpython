import CodexBMinimoFranja

/- Codex B · Un nombre físico aparece en todas las franjas
   suficientemente altas o deja de hacerlo definitivamente. -/
namespace CodexBEstableFranja
open Salidas CodexBPrimerExceso CodexBFranja CodexBMinimoFranja CodexBEntrada
open CodexBPermanencia
variable {x m k B : ℕ}

def Aparece (k x : ℕ) := ∃ P, Franja k P ∧ Fisico P x

theorem alto (p : 0<x) (u : ¬Repite x) (k : ℕ) : LlegaAlto k x := by
  obtain ⟨y,g⟩ := lejos (fuga.mp u) (2^k)
  obtain ⟨i,e,_⟩ := hasta g
  exact ⟨p,i,by rw [e];exact (mayor g).le⟩

theorem siempre (p : Permanece x) (l : x≤k) : Aparece k x := by
  obtain ⟨a,g⟩ := persiste_iff.mp p
  have u := l.trans_lt (Nat.lt_two_pow_self (n:=k))
  obtain ⟨P,h,w⟩ := franja (alto a.1 (fuga.mpr g) k) u
  have q := h.1
  obtain ⟨y,v⟩ := p (P-1) (by omega)
  exact ⟨P,h,unico v.2.2.1 w ▸ v⟩

theorem muchas (h : ∀ B, ∃ k≥B, Aparece k x) : Permanece x := by
  intro b m
  obtain ⟨k,l,P,g,r⟩ := h b
  have v := l.trans_lt (Nat.lt_two_pow_self (n:=k))
  have u := g.1
  exact activo ⟨P,r⟩ m (by omega)

theorem estable (x : ℕ) : ∃ n, ∀ k≥n, Aparece k x ↔ Permanece x := by
  by_cases p : Permanece x
  · exact ⟨x,fun _ l=>⟨fun _=>p,fun q=>siempre q l⟩⟩
  have v := mt (muchas (x:=x)) p
  push Not at v
  obtain ⟨n,f⟩ := v
  exact ⟨n,fun k l=>iff_of_false (f k l) p⟩

theorem minimo_si (p : 0<x) (h : ¬Repite x) (k : ℕ) :
    CodexBMinimoFranja.minimo k≤x := cota (alto p h k)

theorem menor_fuga (m : ℕ) :
    (∃ n, ∀ k≥n, CodexBMinimoFranja.minimo k=m) ↔
      0<m ∧ ¬Repite m ∧ ∀ x, 0<x → ¬Repite x → m≤x := by
  constructor
  · rintro ⟨n,h⟩
    have e : Permanece m := muchas (by
      intro B
      let k := n+B+1
      refine ⟨k,by omega,?_⟩
      rw [←h k (by omega)]
      exact aparece (by omega))
    exact ⟨(CodexBPermanencia.minimo e).1,fuga.mpr (escapa e),
      fun _ p r=>(h n le_rfl) ▸ minimo_si p r n⟩
  rintro ⟨p,a,h⟩
  classical
  have v := minimo_si p a
  by_contra! g
  let f := CodexBMinimoFranja.minimo
  have s : ∃ j, ∀ k, f k≤f j := by
    have b : ∃ u, ∀ k, f k≤u := ⟨m,v⟩
    let y := Nat.find b
    have hy : ∀ k, f k≤y := Nat.find_spec b
    by_cases t : ∃ j, f j=y
    · obtain ⟨j,w⟩ := t;exact ⟨j,by rw [w];exact hy⟩
    have l := (dato 0).1
    have r := hy 0
    change 0<f 0 at l
    have c : ∀ k, f k≤y-1 := fun k=>by
      have := hy k
      have e : f k≠y := fun e=>t ⟨_,e⟩
      omega
    exact (Nat.find_min b (show y-1<y by omega) c).elim
  obtain ⟨j,w⟩ := s
  have e : ∀ k≥j, f k=f j := fun k l=>le_antisymm (w k) (mono l)
  have b : Permanece (f j) := muchas (by
    intro B
    refine ⟨j+B+1,by omega,?_⟩
    rw [←e (j+B+1) (by omega)]
    exact aparece (by omega))
  have d := h (f j) (CodexBPermanencia.minimo b).1 (fuga.mpr (escapa b))
  obtain ⟨k,l,t⟩ := g j
  exact t ((e k l).trans (le_antisymm (v j) d))

end CodexBEstableFranja

#print axioms CodexBEstableFranja.estable
#print axioms CodexBEstableFranja.menor_fuga
