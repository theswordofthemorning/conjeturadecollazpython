/- A plazo hasta dos, cuando las hojas del lado derecho permanecen
   altas, hay una condición ternaria exacta para el descenso en red. -/
import CruceHojasAltas
namespace RedDosFechas
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales RedHuellas
open InduccionImpares HojasAltasDos CruceHojasAltas RaicesGrafo

def Altas (p H : Nat) := ∀ t, Hojas H (81*p+20) t → 54*p+13≤t
def Dentro (p H b : Nat) := b=81*p+20 ∨ Hojas H (81*p+20) b

variable {p H a b q t : Nat}

theorem hojaViva (u : Hojas H a t) (g : t%9=2) : False := by
  obtain ⟨_,_,h⟩ := u
  exact AislamientoCero.vivo g h.2

theorem unico (g : Altas p H) (j : H≤2) (v : ¬Clase p H)
    (c : q<p+1) (o : Lado q a) (w : Hojas H (81*p+20) t)
    (r : Hojas H a t) : a=81*p+20 := by
  have b := g t w
  have y := formas (by omega) (show 81*p+20≤81*p+20 from Nat.le_refl _) b j w
  have x := formas (show a%9=2 by unfold Lado at o; omega)
    (by unfold Lado at o; omega) b j r
  rcases o with rfl|rfl
  · exact False.elim (izquierda x b (by omega))
  by_cases h : q<p
  · exact False.elim (v (cruce y x b h))
  omega

theorem conservar (g : Altas p H) (j : H≤2) (v : ¬Clase p H) (d : Red (p+1) H a b) :
    Dentro p H a ↔ Dentro p H b := by
  induction d with
  | @hoja l x s c o h =>
    have r : x%9=2 := by unfold Lado at o; omega
    constructor
    · rintro (rfl|k)
      · exact Or.inr h
      exact False.elim (hojaViva k r)
    rintro (rfl|k)
    · exact False.elim (hojaViva h (by omega))
    exact Or.inl (unico g j v c o k h)
  | vuelta _ ih => exact ih.symm
  | unir _ _ i k => exact i.trans k

theorem necesario (g : Altas p H) (j : H≤2) (m : Menor (2*p+1) (p+1) H) : Clase p H := by
  obtain ⟨w,f,_,d⟩ := m
  rw [EntrarBloques.origenDerecho,show 9*(9*p+2)+2=81*p+20 by omega] at d
  apply Classical.byContradiction
  intro v
  have := (conservar g j v d).mp (Or.inl rfl)
  have h : origen w%9=2 ∧ origen w<81*p+20 := by unfold origen; split <;> omega
  rcases this with b|b
  · omega
  exact hojaViva b h.1

theorem visitante (h : p%81=8 ∨ p%81=14) :
    ∃ q, q<p ∧ Elegido (2*q+1) ∧ Ruta (iterar 2 (81*q+20)) (72*p+17) := by
  rcases h with v|v
  · let q := (32*p-13)/81
    have o : 81*q+20=32*p+7 := by unfold q; omega
    refine ⟨q,by omega,by unfold Elegido; dsimp; omega,?_⟩
    have a : iterar 2 (81*q+20)=72*p+17 := by
      rw [o]
      change T (T _)=_
      unfold T
      split <;> split <;> omega
    rw [a]
    exact mismo _
  let q := (64*p-5)/81
  have o : 81*q+20=64*p+15 := by unfold q; omega
  refine ⟨q,by omega,by unfold Elegido; dsimp; omega,?_⟩
  have a : iterar 2 (81*q+20)=16*(9*p+2)+3 := by
    rw [o]
    change T (T _)=_
    unfold T
    split <;> split <;> omega
  rw [a,show 72*p+17=8*(9*p+2)+1 by omega]
  exact TerminalesHuella.uno (deTres _)

theorem suficiente (h : Clase p H) : Menor (2*p+1) (p+1) H := by
  rcases h with ⟨j,v⟩|⟨j,v⟩
  · exact AtajoDerecho.doce v (by omega) j
  obtain ⟨q,z,e,a⟩ := visitante v
  obtain ⟨s,w⟩ := hay (show 0<54*p+13 by omega)
  have r : Hoja (81*p+20) s :=
    FechasTerminales.paso (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))) w
  have d : Hoja (72*p+17) s :=
    FechasTerminales.paso (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)) w
  refine ⟨2*q+1,by omega,e,?_⟩
  rw [EntrarBloques.origenDerecho,EntrarBloques.origenDerecho,
    show 9*(9*p+2)+2=81*p+20 by omega,show 9*(9*q+2)+2=81*q+20 by omega]
  exact .unir (.hoja (l:=p) (by omega) (Or.inr rfl) ⟨0,by omega,r⟩)
    (.vuelta (.hoja (l:=q) (by omega) (Or.inr rfl) ⟨2,j,TerminalesHuella.unir a d.1,d.2⟩))

theorem exacto (g : Altas p H) (j : H≤2) : Menor (2*p+1) (p+1) H ↔ Clase p H :=
  ⟨necesario g j,suficiente⟩

end RedDosFechas
#print axioms RedDosFechas.necesario
#print axioms RedDosFechas.visitante
#print axioms RedDosFechas.suficiente
#print axioms RedDosFechas.exacto
