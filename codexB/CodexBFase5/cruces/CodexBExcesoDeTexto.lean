import CodexBPalabrasReales

/- Codex B · Cada pieza consume nueve tritos por unidad de
   tiempo más el exceso del peso de origen sobre once. -/
namespace CodexBExcesoDeTexto
open CodexBArranque CodexBTextoDeUves CodexBInventarioDePesos
open CodexBPalabrasDeRed CodexBPalabrasReales CodexBFilasDeLectura
open CodexBPrefijoDeOnce (Debil)
open Pieza
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
  padres tipo palabras
variable {r n x y : ℕ} {d : Pieza} {L : List Pieza} {a : ℕ → Bool}

def origen : Pieza → ℕ
  | una r _ => r
  | dos r _ => r

def exceso : List Pieza → ℕ
  | [] => 0
  | f::K => extra (origen f)+exceso K

theorem unidad (p : enlace d x y) : precio d=9*paso d+extra (origen d) := by
  cases d with
  | una r s =>
    rw [enlace] at p
    have u := CodexBIntermedioNecesario.necesario p
    have f := CodexBCorteCatorce.peso_final u
    have := u.1
    rw [precio,CodexBCorteCatorce.tritos,paso,origen,extra]
    omega
  | dos r s =>
    rw [enlace] at p
    have := (CodexBCincoPuertas.ancho p.1).1
    rw [precio,CodexBNudoCorto.h,paso,origen,extra];omega

theorem coste (p : lee L x y) : total L=9*largo L+exceso L := by
  induction L generalizing x with
  | nil => rfl
  | cons d L ih =>
    obtain ⟨z,g,h⟩ : ∃ z, enlace d x z ∧ lee L z y := p
    rw [total,unidad g,ih h,largo,exceso]
    omega

theorem valor (p : Padre r) (h : L∈palabras a n r) : total L=9*n+exceso L := by
  obtain ⟨_,i,_,_,_,e,_⟩ := (exactas p).mp h
  rw [coste e,i]

theorem cero (p : Padre r) (h : L∈palabras a n r) : Debil L ↔ exceso L=0 := by
  obtain ⟨_,i,_⟩ := existe p h
  rw [Debil,i,valor p h];omega

variable {R : Type*} [CommSemiring R]

def masa (X : R) (A : List (List Pieza)) := (A.map (fun L=>X^exceso L)).sum
def porPadre (X : R) (a : ℕ → Bool) (n r : ℕ) := masa X (palabras a n r)
def porClase (X : R) (a : ℕ → Bool) (n i : ℕ) := ((padres i).map (porPadre X a n)).sum

theorem agrega_suma (X : R) (U : List ℕ) (f : ℕ → Pieza) (g : ∀ t, origen (f t)=r)
    (a : ℕ → Bool) (n : ℕ) :
    masa X (agrega f (palabras a n) U)=X^extra r*(U.map (porPadre X a n)).sum := by
  induction U with
  | nil => simp [agrega,masa]
  | cons t U ih =>
    have e : masa X ((palabras a n t).map (fun L=>f t::L))=X^extra r*porPadre X a n t := by
      simp only [porPadre,masa,List.map_map,Function.comp_def,exceso,g,pow_add,
        List.sum_map_mul_left]
    rw [agrega,List.flatMap_cons,←agrega,masa,List.map_append,List.sum_append,
      ←masa,e,←masa,ih,List.map_cons,List.sum_cons,mul_add]

theorem junta (X : R) (U V : List (List Pieza)) :
    masa X (U++V)=masa X U+masa X V := by rw [masa,List.map_append,List.sum_append];rfl

end CodexBExcesoDeTexto
#print axioms CodexBExcesoDeTexto.coste
#print axioms CodexBExcesoDeTexto.valor
#print axioms CodexBExcesoDeTexto.cero
#print axioms CodexBExcesoDeTexto.agrega_suma
