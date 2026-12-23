import CodexBAlturaGarner

/- Codex B · Para todo número de filas, todos los pesos bastante
   grandes, y a cada peso todas las cantidades suficientemente
   grandes de divisiones, se logran las dos fechas prescritas.
   Las definiciones coinciden con GarnerEnunciado del laboratorio. -/
namespace CodexBGarnerDirecto
open CodexBAlturaGarner CodexBFilasEnteras
variable {m : ℕ}

def FormaGarner : Prop :=
  ∀ L N : ℕ, ∃ n h s : ℕ, N ≤ n ∧ ∀ i, i ≤ L → altura (n + i) h ∧ mitades (n + i) h = s

theorem filas (p : 0<m) (L : ℕ) : ∃ W, ∀ w≥W, ∀ B, ∃ S, ∀ s≥S,
    ∃ t>B, ∀ i≤L, ∀ r<m, altura (r+m*(t+i)) (s+w) ∧ mitades (r+m*(t+i)) (s+w)=s := by
  obtain ⟨W,f⟩ := todas p L
  refine ⟨W,fun w l B=>?_⟩
  obtain ⟨H,g⟩ := f w l
  refine ⟨H+2*w+m*B+3,fun s e=>?_⟩
  obtain ⟨d,u⟩ := Nat.exists_eq_add_of_le (show 3≤s by omega)
  have h : m*B<2^(d-2*w)*8 := by
    have := Nat.lt_two_pow_self (n:=d-2*w)
    omega
  obtain ⟨t,a,v⟩ := g d (by omega) 8 (by decide) B h
  rw [show s=d+3 by omega]
  exact ⟨t,a,fun i b r k=>CodexBAlturaGarner.final (v i b r k)⟩

theorem rachas (L : ℕ) : ∃ W, ∀ w≥W, ∀ N, ∃ S, ∀ s≥S,
    ∃ n>N, ∀ i≤L, altura (n+i) (s+w) ∧ mitades (n+i) (s+w)=s := by
  obtain ⟨W,f⟩ := filas (by decide : 0<1) L
  refine ⟨W,fun w l N=>?_⟩
  obtain ⟨S,g⟩ := f w l N
  refine ⟨S,fun s p=>?_⟩
  obtain ⟨n,t,a⟩ := g s p
  exact ⟨n,t,fun i h=>by simpa using a i h 0 (by decide)⟩

theorem conjetura_garner : FormaGarner := by
  intro L N
  obtain ⟨W,f⟩ := rachas L
  obtain ⟨S,g⟩ := f W le_rfl N
  obtain ⟨n,t,h⟩ := g S le_rfl
  exact ⟨n,S+W,S,t.le,h⟩

end CodexBGarnerDirecto

#print axioms CodexBGarnerDirecto.filas
#print axioms CodexBGarnerDirecto.rachas
#print axioms CodexBGarnerDirecto.conjetura_garner

