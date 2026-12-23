import CodexBEntradaUnica

/- Codex B · En las parejas de diferencia dos se conoce el orden
   en los tres puntos de la comparación por las pendientes solas. -/
namespace CodexBOrdenDelCruce
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBPadresDelCruce CodexBRedDeOmar
open CodexBNudoCorto CodexBTextoDeUves CodexBFilasDeLectura
open CodexBSubfamiliasDelCruce CodexBSignoDeLasRamas
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r t s v x z a : ℕ} {L K : List Pieza}

theorem excluye (p : lee L x z) (q : lee K a z) (l : a<x) : ¬Minima x :=
  fun e=>l.not_ge (e a ⟨z,_,_,CodexBRutaAbierta.abre p,CodexBRutaAbierta.abre q⟩)

theorem reloj (p : Pareja t r) (s : ℕ) : total [.dos r s]=peso 16 t+9 := by
  rw [total,total,precio,h,p.2.2.2.2.1]

theorem tres (p : Pareja t r) (f : Nudo r s a z) (l : lee (final t s) x z) : a<x := by
  have g := (simple (.dos r s) _ _).mpr f
  apply (compara_ramas g l (by simp [largo,paso]) (by simp [final,largo,paso])).mpr
  rw [factor,factor,reloj p,peso3]
  rcases p.2.2.2.2.2 with u|u <;> rw [u] <;> simp only [final,largo,paso] <;> decide

theorem siete (p : Pareja t r) (f : Nudo r s a z) (l : lee (larga v t s) x z)
    (u : peso 16 v=11) : a<x := by
  have g := (simple (.dos r s) _ _).mpr f
  apply (compara_ramas g l (by simp [largo,paso]) (by simp [larga,final,largo,paso])).mpr
  rw [factor,factor,reloj p,peso7,u]
  rcases p.2.2.2.2.2 with e|e <;> rw [e] <;> simp only [larga,final,largo,paso] <;> decide

theorem peso9 (t s : ℕ) : total (entera t s)=peso 16 t+76 := by
  rw [entera,total,peso7,precio,h,show peso 16 159=11 by decide +kernel,
    show peso 16 327679=16 by decide +kernel]
  omega

theorem nueve (p : Pareja t r) (f : Nudo r s a z) (l : lee (entera t s) x z) : x<a := by
  have g := (simple (.dos r s) _ _).mpr f
  apply (compara_ramas l g (by simp [entera,larga,final,largo,paso]) (by simp [largo,paso])).mpr
  rw [factor,factor,reloj p,peso9]
  rcases p.2.2.2.2.2 with e|e <;> rw [e] <;> simp only [entera,larga,final,largo,paso] <;> decide

theorem completo (p : Pareja t r) (l : lee (final t s) x z) (j : s%9=0) :
    ∃ a, Nudo r s a z ∧ ¬CodexBPrevioDeV.previo a ∧ CodexBExtremosDeRama.Inicio a := by
  obtain ⟨b,i,q⟩ := separa l
  obtain ⟨a,u,v,_⟩ := CodexBFormaDelCruce.vuelta i q j p.2.1 p.2.2.1 p.2.2.2.1
  exact ⟨a,u,CodexBBifurcacionInversa.sin_previo u.1 v i,
    CodexBTresResiduos.fuera_si i.1 (CodexBBifurcacionInversa.tres_ecuaciones u.1 v i)⟩

end CodexBOrdenDelCruce
#print axioms CodexBOrdenDelCruce.tres
#print axioms CodexBOrdenDelCruce.siete
#print axioms CodexBOrdenDelCruce.nueve
#print axioms CodexBOrdenDelCruce.completo
