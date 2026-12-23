import CodexBSignoOptimo

/- Codex B · Si los dos extremos de una cita pueden retroceder
   dentro de un ciclo, se puede quitar un paso a ambos sin cambio
   del margen. En fuga basta la primera cita conocida. -/
namespace CodexBRecortaCita
open Salidas Reinicios CodexBEntrada CodexBSignoOptimo CodexBPerfilEncuentro
open CodexBMargenMinimo (gasto lectura menor toca)
variable {x z d e k l a b : ℕ}

theorem sigue (u : Periodico (iterar d x)) (p : d≤k) :
    Periodico (iterar k x) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [sumar]
  exact despues u i

theorem atras (u : Periodico (iterar k x)) (v : Periodico (iterar l z))
    (g : Optima z x (k+1) (l+1)) : Optima z x k l := by
  have e := g.1
  rw [CodexBVisita.paso,CodexBVisita.paso] at e
  have h := inyectivo u v e
  refine ⟨h,?_⟩
  rw [←g.2,gasto,gasto,CodexBImparesDistintos.peso_uno,CodexBImparesDistintos.peso_uno,
    h,Nat.dist_add_add_right,Nat.dist_add_add_right]

theorem recorta (u : Periodico (iterar d x)) (v : Periodico (iterar e z))
    (g : Optima z x k l) : ∃ i j, Optima z x i j ∧ (i≤d ∨ j≤e) := by
  induction k generalizing l with
  | zero => exact ⟨_,_,g,.inl (Nat.zero_le _)⟩
  | succ k ih =>
    cases l with
    | zero => exact ⟨_,_,g,.inr (Nat.zero_le _)⟩
    | succ l =>
      by_cases h : k+1≤d ∨ l+1≤e
      · exact ⟨_,_,g,h⟩
      exact ih (atras (sigue u (by omega)) (sigue v (by omega)) g)

theorem sin_vuelta (p : ¬Repite z) (t : iterar d x=iterar e z) : Optima z x d e := by
  obtain ⟨i,j,b,a⟩ := toca ((CodexBIdentidad.shortcut _ _).mpr ⟨_,_,t⟩)
  obtain ⟨f,g⟩ := CodexBMargenMinimo.libre p t b
  refine ⟨t,?_⟩
  rw [←a,←Nat.cast_inj (R:=ℝ),lectura,lectura,f,g]

theorem corte (z : ℕ) : ∃ r, ∀ x d e, iterar d x=iterar e z →
    ∃ i j, Optima z x i j ∧ (i≤d+r ∨ j≤e+r) := by
  by_cases g : Repite z
  · obtain ⟨r,p⟩ := g
    refine ⟨r,fun n i j t=>?_⟩
    have h := sigue p (Nat.le_add_left r j)
    have u : Periodico (iterar (i+r) n) := by rw [sumar,t,←sumar];exact h
    obtain ⟨k,l,q,b⟩ := toca ((CodexBIdentidad.shortcut _ _).mpr ⟨_,_,t⟩)
    exact recorta u h (k:=k) (l:=l) ⟨q,b⟩
  exact ⟨0,fun _ _ _ e=>⟨_,_,sin_vuelta g e,.inl le_rfl⟩⟩

end CodexBRecortaCita
#print axioms CodexBRecortaCita.atras
#print axioms CodexBRecortaCita.recorta
#print axioms CodexBRecortaCita.sin_vuelta
#print axioms CodexBRecortaCita.corte
