import CodexBRedDeOmar

/- Codex B · Decisión sin plazo supuesto. Basta explorar 98 pasos
   de T desde el candidato y 126 desde el compañero menor. En al
   menos uno de los dos lados bastan 28. Sólo se usan estas piezas. -/
namespace CodexBNoventaYOcho
open CodexBTextoDeUves CodexBRutaAbierta CodexBRelojesDeRama
open CodexBRedDeOmar CodexBLecturaUnica CodexBRegresaPorUves
variable {x y z n m : ℕ}

theorem recorta (p : Ruta x z n) (q : Ruta y z m) : DecideMenor x y := by
  induction n using Nat.strong_induction_on generalizing z m with
  | h n ih =>
    rcases CodexBRutaAbierta.ultima p with ⟨rfl,_⟩|⟨d,u,i,a,f,h,k⟩
    · exact simetria (directo q)
    rcases CodexBRutaAbierta.ultima q with ⟨rfl,_⟩|⟨e,v,j,b,g,l,_⟩
    · exact directo p
    have t : i<n := by have := ancho d;omega
    cases d with
    | una r s =>
      cases e with
      | una w m =>
        have eq := (corta f g).2.2
        subst v
        exact ih _ t h l
      | dos w m => exact simetria (cruce l g b h f)
    | dos r s =>
      cases e with
      | una w m => exact cruce h f a l g
      | dos w m =>
        have eq := (CodexBNudoCorto.atras f g).2
        subst v
        exact ih _ t h l

theorem equivalencia : (∃ y, y<x ∧ Misma x y) ↔ Testigo x := by
  constructor
  · rintro ⟨y,g,z,i,j,p,q⟩
    exact (recorta p q).1 g
  rintro ⟨y,z,i,j,g,_,p,q⟩
  exact ⟨y,g,z,i,j,p,q⟩

theorem minimo : Minima x ↔ ¬Testigo x := by
  rw [←equivalencia,Minima]
  exact ⟨fun h ⟨y,t,f⟩=>t.not_ge (h _ f),
    fun h y f=>le_of_not_gt fun t=>h ⟨y,t,f⟩⟩

theorem plazos (g : ¬Minima x) :
    ∃ y z i j, CodexBCincoDescartes.Descarta x y ∧ Ruta x z i ∧ Ruta y z j ∧
      14*i≤98 ∧ 14*j≤126 ∧ (14*i≤28 ∨ 14*j≤28) := by
  obtain ⟨y,z,i,j,h,e,p,q⟩ := not_not.mp (mt minimo.mpr g)
  exact ⟨y,z,i,j,descarta ⟨z,i,j,p,q⟩ h,p,q,by unfold Cota at e;omega⟩

end CodexBNoventaYOcho
#print axioms CodexBNoventaYOcho.recorta
#print axioms CodexBNoventaYOcho.equivalencia
#print axioms CodexBNoventaYOcho.minimo
#print axioms CodexBNoventaYOcho.plazos
