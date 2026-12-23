import CodexBAislamiento31483
import CodexBPadre327679

/- Codex B · Unión de la red anterior y la ventana de 17.
   Se puede alternar entre las dos relaciones sin límite de longitud.
   Las dos clases de índices que vamos a utilizar son puntos aislados
   para la red de 14 y 28. -/
namespace CodexBRedesEn31483
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBPrueba31483 CodexBDosRectas17 CodexBRedDePlazo
open CodexBPrevioDeV CodexBRestosDeEntrada CodexBUltimoBrazo
open CodexBTextoDeUves CodexBRedDeOmar CodexBRutaAbierta
variable {n x y z : ℕ}

def borde (n : ℕ) := n ≡ 0 [MOD 177147] ∨ n ≡ 52923 [MOD 177147]
def paso (x y : ℕ) := toca 17 x y ∨ Misma x y
def union17 := Relation.EqvGen paso
def primera (x : ℕ) := ∀ y, union17 x y → x≤y

theorem sin_entrada (l : borde n) : ¬previo (A n) := by
  intro h
  rcases l with l|l <;> unfold Nat.ModEq at l
  · rcases resto h with g|g
    · rw [show V (A n)%19683=15718 by rw [V,A];omega] at g
      exact absurd g (by decide +kernel)
    rw [show V (A n)%6561=2596 by rw [V,A];omega] at g
    exact absurd g (by decide +kernel)
  rcases resto h with g|g
  · rw [show V (A n)%19683=9562 by rw [V,A];omega] at g
    exact absurd g (by decide +kernel)
  rw [show V (A n)%6561=3001 by rw [V,A];omega] at g
  exact absurd g (by decide +kernel)

theorem sin_salida (n : ℕ) (d : Pieza) : ¬enlace d (A n) y := by
  intro h
  cases d with
  | una r s =>
    change CodexBDosExcepciones.Cita r s 14 (A n) y at h
    have a := (CodexBIntermedioNecesario.necesario h).2
    have g := h.1.2
    rw [A] at g
    rw [show r=31483 by omega,show iterar 14 31483%108=74 by decide +kernel,
      CodexBCorteCatorce.marca] at a
    split_ifs at a <;> omega
  | dos r s =>
    change CodexBNudoCorto.Nudo r s (A n) y at h
    obtain ⟨j,e⟩ := h.2.2.1
    rw [show A n=31483+2^16*(18*n) by rw [A];ring,
      (alzar _ _ _).1,show iterar 16 31483=85106 by decide +kernel,
      show peso 16 31483=11 by decide +kernel,CodexBCincoPuertas.puerta] at e
    split_ifs at e <;> omega

theorem aislado (l : borde n) (h : Misma (A n) y) : y=A n := by
  obtain ⟨w,i,j,u,v⟩ := h
  rcases CodexBRutaAbierta.primera u with ⟨e,_⟩|⟨d,_,_,_,g,_⟩
  · subst w
    exact (vacia v (sin_entrada l)).1
  exact False.elim (sin_salida n d g)

theorem simetria (p : paso x y) : paso y x := by
  rcases p with ⟨a,b,i,u,j,v,e⟩|h
  · exact .inl ⟨b,a,j,v,i,u,e.symm⟩
  exact .inr (simetrica h)

theorem incluye17 (g : grupo 17 x y) : union17 x y := by
  induction g with
  | rel _ _ a => exact .rel _ _ (.inl a)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih2 => exact .trans _ _ _ ih ih2

theorem menor (h : primera x) : minimo 17 x := fun y p=>h y (incluye17 p)

end CodexBRedesEn31483
#print axioms CodexBRedesEn31483.aislado
#print axioms CodexBRedesEn31483.incluye17
#print axioms CodexBRedesEn31483.menor
