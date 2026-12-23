import CodexBParejasDelGrupo

/- Codex B · Una vez retirada la cola común, si alguna rama
   supera las nueve unidades la que tarda más empezó más abajo. -/
namespace CodexBOrdenAlSepararse
open CodexBTextoDeUves CodexBLecturaUnica CodexBRegresaPorUves
open CodexBCincoUnidades CodexBSufijoDeCinco CodexBPrevioDeV
open CodexBDosExcepciones CodexBNudoCorto
open CodexBRutaAbierta (Ruta vacia)
open CodexBSignoDeLasRamas (compara_ramas)
open Pieza
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z u v w a b r s t m : ℕ} {L K : List Pieza} {d : Pieza}

theorem ruta (p : vuelve L z x) : Ruta x z (largo L) := by
  rw [←al_reves]
  exact CodexBRutaAbierta.abre p

theorem lejos (e : entera (dos r s)) (p : vuelve (dos r s::L) z x)
    (q : vuelve (una t m::K) z y)
    (l : ¬(largo (dos r s::L)≤9 ∧ largo (una t m::K)≤9)) :
    x<y ↔ 9<largo (dos r s::L) := by
  obtain ⟨a,f,g⟩ := (cabeza _ _ _ _).mp p
  obtain ⟨b,c,j⟩ := (cabeza _ _ _ _).mp q
  change Nudo r s a z at f
  change Cita t m 14 b z at c
  have t0 : m=s := c.2.1.2.symm.trans f.2.1.2
  subst m
  simp only [largo,paso] at l ⊢
  cases K with
  | nil =>
    have h : y=b := j
    subst y
    rw [largo] at l
    have o := suficiencia (ruta g) (by omega) (CodexBCincoUnidades.simple f c)
    omega
  | cons d K =>
    obtain ⟨u,k,v⟩ := (cabeza _ _ _ _).mp j
    obtain ⟨j0,h⟩ := CodexBBifurcacionInversa.separa f e c k
    obtain ⟨rfl,b0⟩ := vacia (ruta g) h
    have c0 := segunda f e c ⟨d,u,k⟩
    rw [largo,j0] at l
    cases d with
    | una _ _ => rw [paso] at j0;omega
    | dos _ _ =>
      have o := suficiencia (ruta v) (by omega) (CodexBCincoUnidades.doble f.1 c0 k)
      omega

theorem corta (p : vuelve L z x) (q : vuelve K z y)
    (f : vuelve L w u) (g : vuelve K w v) (i : largo L≤9) (j : largo K≤9) :
    x<y ↔ u<v := by
  rw [←al_reves] at i j
  exact (compara_ramas p q i j).trans (compara_ramas f g i j).symm

theorem cruce (e : entera (dos r s)) (p : vuelve (dos r s::L) z x)
    (q : vuelve (una t m::K) z y) (f : vuelve (dos r s::L) w u)
    (g : vuelve (una t m::K) w v) : x<y ↔ u<v := by
  by_cases l : largo (dos r s::L)≤9 ∧ largo (una t m::K)≤9
  · exact corta p q f g l.1 l.2
  exact (lejos e p q l).trans (lejos e f g l).symm

end CodexBOrdenAlSepararse
#print axioms CodexBOrdenAlSepararse.lejos
#print axioms CodexBOrdenAlSepararse.corta
#print axioms CodexBOrdenAlSepararse.cruce
