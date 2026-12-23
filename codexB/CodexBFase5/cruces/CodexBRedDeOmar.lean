import CodexBRelojesDeRama

/- Codex B · La relación más pequeña de equivalencia que contiene
   las dos piezas. La transitividad se obtiene comparando los dos
   recorridos que salen del viajero común. -/
namespace CodexBRedDeOmar
open IgualdadIdentitaria CodexBTextoDeUves CodexBRutaAbierta CodexBRelojesDeRama
open CodexBSufijoDeCinco
variable {x y z w n m : ℕ} {d : Pieza} {E : ℕ → ℕ → Prop}

def Misma (x y : ℕ) := ∃ z n m, Ruta x z n ∧ Ruta y z m
def Minima (x : ℕ) := ∀ y, Misma x y → x≤y

theorem refl (x : ℕ) : Misma x x := ⟨x,0,0,quieta x,quieta x⟩

theorem simetrica (p : Misma x y) : Misma y x := by
  obtain ⟨z,i,j,h,k⟩ := p
  exact ⟨z,j,i,k,h⟩

theorem transitiva (p : Misma x y) (q : Misma y z) : Misma x z := by
  obtain ⟨a,i,j,h,k⟩ := p
  obtain ⟨b,n,m,f,g⟩ := q
  rcases le_total j n with t|t
  · exact ⟨b,_,_,une h (anterior k f t),g⟩
  exact ⟨a,_,_,h,une g (anterior f k t)⟩

theorem equivalencia : Equivalence Misma := ⟨refl,simetrica,transitiva⟩

theorem incluye (e : enlace d x y) : Misma x y := ⟨y,_,0,una e,quieta _⟩

theorem generada (t : Equivalence E) (h : ∀ {d a b}, enlace d a b → E a b) (g : Misma x y) :
    E x y := by
  have via {a b k : ℕ} (l : Ruta a b k) : E a b := by
    obtain ⟨L,p,rfl,u⟩ := l
    clear p
    induction L generalizing a with
    | nil => rw [lee] at u;rw [u];exact t.refl b
    | cons d L ih =>
      rw [lee] at u
      obtain ⟨w,r,s⟩ := u
      exact t.trans (h r) (ih s)
  obtain ⟨_,_,_,p,q⟩ := g
  exact t.trans (via p) (t.symm (via q))

theorem misma_clase (g : Misma x y) : Identicos x y := by
  refine generada ⟨identicos_refl,identicos_symm,identicos_trans⟩ ?_ g
  intro d a b h
  have e := CodexBFilasDeLectura.descarta (by simp : [d]≠[]) ((simple _ _ _).mpr h)
  exact identicos_symm e.2.2.1

theorem positivo (p : Ruta x y n) (h : 0<y) : 0<x := by
  rcases primera p with a|⟨d,u,_,_,f,_⟩
  · omega
  exact (CodexBFilasDeLectura.descarta (by simp : [d]≠[]) ((simple _ _ _).mpr f)).1

theorem descarta (g : Misma x y) (l : y<x) : CodexBCincoDescartes.Descarta x y := by
  refine CodexBCincoDescartes.descarta ?_ l (misma_clase g)
  obtain ⟨z,i,j,p,q⟩ := g
  have e := (sube p).1
  exact positivo q (by omega)

end CodexBRedDeOmar
#print axioms CodexBRedDeOmar.equivalencia
#print axioms CodexBRedDeOmar.incluye
#print axioms CodexBRedDeOmar.generada
#print axioms CodexBRedDeOmar.misma_clase
#print axioms CodexBRedDeOmar.descarta
