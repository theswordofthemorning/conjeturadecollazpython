import CodexBTablasV

/- Codex B · Mínimos exactos de fecha y peso para dos V consecutivas.
   El impedimento vale incluso sin conservar el orden de los pares. -/
namespace CodexBRelojV
open Salidas Reinicios CodexBTrazo CodexBVRepetidas CodexBDosCopias CodexBTablasV
variable {D w n i H : ℕ}

theorem minimo (g : Dos D w) : 23≤D := by
  by_contra! l
  by_cases t : D%2=0
  · exact excluye22 (aumenta g (by omega) (by omega))
  · exact excluye21 (aumenta g (by omega) (by omega))

theorem fecha (D : ℕ) : (∃ w, Dos D w) ↔ 23≤D := by
  constructor
  · rintro ⟨w,h⟩
    exact minimo h
  intro k
  by_cases l : D%2=0
  · exact ⟨5,aumenta (olvida copia24) (by omega) (by omega)⟩
  · exact ⟨5,aumenta (olvida copia23) (by omega) (by omega)⟩

theorem unico (g : Dos 23 w) : w=5 := by
  by_contra l
  exact excluye23 l g

theorem cinco (D : ℕ) : Ordenada D 5 ↔ 23≤D := by
  constructor
  · rintro ⟨_,h⟩
    exact minimo (olvida h)
  intro k
  by_cases l : D%2=0
  · exact amplia (D:=24) ⟨_,copia24⟩ (by omega) (by omega)
  · exact amplia (D:=23) ⟨_,copia23⟩ (by omega) (by omega)

theorem corto (n : ℕ) (p : peso 9 (V n)≤2) (q : peso 9 (V (n+1))≤2) :
    peso 9 (V n)=2 ∧
    (iterar 9 (V n)%27=19 ∨ iterar 9 (V n)%27=23) := by
  have k : ∀ i : Fin 256, peso 9 (V i.val)≤2 → peso 9 (V (i.val+1))≤2 →
      peso 9 (V i.val)=2 ∧ (iterar 9 (V i.val)=19 ∨ iterar 9 (V i.val)=23) := by
    decide +kernel
  have t (j : ℕ) : V (n+j)=V (n%256+j)+2^9*(3*(n/256)) := by
    unfold V
    omega
  have a := alzar 9 (V (n%256)) (3*(n/256))
  have b := alzar 9 (V (n%256+1)) (3*(n/256))
  have e : V n=V (n%256)+2^9*(3*(n/256)) := t 0
  rw [e,a.2] at p
  rw [t 1,b.2] at q
  obtain ⟨g,h⟩ := k ⟨n%256,Nat.mod_lt _ (by decide)⟩ p q
  change peso 9 (V (n%256))=2 at g
  change iterar 9 (V (n%256))=19 ∨ iterar 9 (V (n%256))=23 at h
  rw [e,a.2,a.1,g]
  norm_num
  omega

theorem resto (g : Par D w n i) (l : 9≤D) (m : w≤2) :
    (2^(D-9)*V n)%27=19 ∨ (2^(D-9)*V n)%27=23 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  have t := corta g.1
  have v := corta g.2
  have l₁ := t.2
  have l₂ := v.2
  obtain ⟨a,b⟩ := corto i (by omega) (by omega)
  have f := t.1
  rw [show peso d (iterar 9 (V i))=0 by omega] at f
  have e := (nulo _).mp f
  rw [e] at b
  rwa [show 9+d-9=d by omega]

theorem peso_minimo (g : Dos D w) : 3≤w := by
  have d := minimo g
  by_contra! k
  obtain ⟨i,a⟩ := g 0
  obtain ⟨j,b⟩ := g 1
  have p := resto a (by omega) (by omega)
  have q := resto b (by omega) (by omega)
  norm_num [V] at p q
  omega

theorem tres (D : ℕ) : Dos D 3 ↔ (D%2=0 ∧ 44≤D) ∨ (D%2=1 ∧ 49≤D) := by
  constructor
  · intro e
    by_contra h
    by_cases g : D%2=0
    · exact excluye42 (aumenta e (by omega) (by omega))
    · exact excluye47 (aumenta e (by omega) (by omega))
  rintro (h|h)
  · exact aumenta (olvida copia44) h.2 (by omega)
  · exact aumenta (olvida copia49) h.2 (by omega)

theorem cuatro (D : ℕ) : Dos D 4 ↔ (D%2=0 ∧ 32≤D) ∨ (D%2=1 ∧ 27≤D) := by
  constructor
  · intro e
    by_contra h
    by_cases g : D%2=0
    · exact excluye30 (aumenta e (by omega) (by omega))
    · exact excluye25 (aumenta e (by omega) (by omega))
  rintro (h|h)
  · exact aumenta (olvida copia32) h.2 (by omega)
  · exact aumenta (olvida copia27) h.2 (by omega)

theorem total (g : Dos D w) : 28≤D+w := by
  have := minimo g
  have := peso_minimo g
  by_cases u : w=3
  · subst w;have := (tres D).mp g;omega
  by_cases v : w=4
  · subst w;have := (cuatro D).mp g;omega
  omega

theorem clasica (H : ℕ) : (∃ D w, Dos D w ∧ D+w=H) ↔ 28≤H := by
  constructor
  · rintro ⟨D,w,g,rfl⟩
    exact total g
  intro h
  obtain ⟨_,l⟩ := (cinco (H-5)).mpr (by omega)
  exact ⟨_,_,olvida l,by omega⟩

end CodexBRelojV
#print axioms CodexBRelojV.fecha
#print axioms CodexBRelojV.unico
#print axioms CodexBRelojV.cinco
#print axioms CodexBRelojV.peso_minimo
#print axioms CodexBRelojV.tres
#print axioms CodexBRelojV.cuatro
#print axioms CodexBRelojV.clasica
