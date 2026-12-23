import CodexBCortesYOmisiones
import CodexBCopiasEnProgresion
import CodexBSinRadioDeEncuentro

/- Codex B · Una respuesta negativa puede basarse en cualquier
   cantidad finita de cifras, distinta para cada viajero. La
   conclusión vale aunque las respuestas positivas carezcan de regla. -/
namespace CodexBPermisosLocales
open Salidas (iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBPermiso45
open CodexBMinimoDeDieciocho (exacta)
open CodexBCortesCriticos (critico)
open CodexBRetrocesoDeUnaClase (permanece levanta)
attribute [local irreducible] Salidas.T iterar QuinceMenos.pendientes
variable {P : Permiso} {w z u v y m : ℕ}

def rechazo (P : Permiso) (w : ℕ) :=
  ∃ m, 0<m ∧ ∀ u, viajero u → u ≡ w [MOD m] → ¬P u
def localmente (P : Permiso) := ∀ w, viajero w → ¬P w → rechazo P w
def repetible (P : Permiso) :=
  ∃ m, 0<m ∧ ∀ w u, viajero w → viajero u → u ≡ w [MOD m] → (P u ↔ P w)

theorem local_de_periodica (a : repetible P) : localmente P := by
  obtain ⟨m,b,h⟩ := a
  exact fun w p c=>⟨m,b,fun u q t e=>c ((h w u p q t).mp e)⟩

theorem recoge (a : ∀ w, viajero w → iterar 44 w=z → rechazo P w) (n : ℕ) :
    ∃ m, 0<m ∧ ∀ w<n, viajero w → iterar 44 w=z →
      ∀ u, viajero u → u ≡ w [MOD m] → ¬P u := by
  induction n with
  | zero => exact ⟨1,by decide,fun _ l=>(Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨m,l,f⟩ := ih
    by_cases b : viajero n ∧ iterar 44 n=z
    · obtain ⟨k,r,g⟩ := a n b.1 b.2
      refine ⟨m*k,Nat.mul_pos l r,fun w h p e u q t=>?_⟩
      by_cases j : w=n
      · subst w
        exact g u q (t.of_dvd (dvd_mul_left _ _))
      exact f w (by omega) p e u q (t.of_dvd (dvd_mul_right _ _))
    refine ⟨m,l,fun w h p e=>f w ?_ p e⟩
    exact lt_of_le_of_ne (by omega) (fun j=>b (j ▸ And.intro p e))

theorem cilindro (c : critico z)
    (a : ∀ w, viajero w → iterar 44 w=z → rechazo P w) :
    ∃ m, 0<m ∧ ∀ y, y ≡ z [MOD m] → bloqueado P y := by
  obtain ⟨q,l,f⟩ := recoge a (2^44*z+1)
  let b := 589824*q
  refine ⟨3^44*b,by unfold b;positivity,fun y t=>?_⟩
  have h : y ≡ z [MOD 3^44*589824] :=
    t.of_dvd (Nat.mul_dvd_mul_left _ (dvd_mul_right _ _))
  have g : y%3=z%3 := h.of_dvd (by decide)
  refine ⟨⟨by rw [g]; exact c.1,permanece c.2 (by decide) h⟩,?_⟩
  rintro ⟨u,p,d,e⟩
  obtain ⟨w,v,r⟩ := levanta (i:=44) (x:=u) (m:=b)
    (show iterar 44 u ≡ z [MOD 3^44*b] by rw [e];exact t)
  have s : viajero w := by
    rw [viajero,←show u%589824=w%589824 from r.of_dvd (dvd_mul_right _ _)]
    exact p
  have o := (CodexBSinRadioDeEncuentro.acota 44 w).1
  rw [v] at o
  exact f w (by omega) s v u p (r.of_dvd (dvd_mul_left _ _)) d

theorem borde (h : exacta (regla P)) (c : critico z) :
    ∃ w, viajero w ∧ iterar 44 w=z ∧ ¬rechazo P w := by
  by_contra! a
  obtain ⟨m,l,f⟩ := cilindro c a
  obtain ⟨y,g,t,e⟩ := CodexBCopiasEnProgresion.copia l
    (show 0<z by have := c.1;omega) z
  exact g.ne' (CodexBCortesYOmisiones.solo_una h (f z (Nat.ModEq.refl _)) (f y t) e)

theorem criterio (a : localmente P) : exacta (regla P) ↔ suficiente P := by
  refine ⟨?_,basta⟩
  intro h z c
  obtain ⟨w,p,e,g⟩ := borde h c
  exact ⟨w,p,of_not_not (fun d=>g (a w p d)),e⟩

theorem periodica (a : repetible P) : exacta (regla P) ↔ suficiente P :=
  criterio (local_de_periodica a)

end CodexBPermisosLocales
#print axioms CodexBPermisosLocales.cilindro
#print axioms CodexBPermisosLocales.borde
#print axioms CodexBPermisosLocales.criterio
#print axioms CodexBPermisosLocales.periodica
