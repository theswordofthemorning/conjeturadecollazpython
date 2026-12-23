import CodexBFilasDeLectura

/- Codex B · La apertura conserva también el coste ternario.
   El peso coincide aun cuando las listas no tengan el mismo
   número de enlaces. -/
namespace CodexBPrecioDeLectura
open Salidas Reinicios CodexBArranque CodexBTextoDeUves CodexBFilasDeLectura
open CodexBCorteCatorce CodexBCuentaCatorce CodexBLecturaUnica Pieza
open CodexBDoceIntermedios (fila columna intermedio)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s x y w z : ℕ} {L K : List Pieza}

theorem mitad (g : emite r) (e : columna (s%9)) :
    tritos r+tritos (medio r s)=CodexBNudoCorto.h r := by
  obtain ⟨a,f,h⟩ := clase.mp g
  obtain ⟨_,_,_,u,_⟩ := CodexBDoceIntermedios.datos f e
  rw [medio,salida_de f h,u,CodexBNudoCorto.h,peso_final h,tritos]
  have := h.1;omega

theorem coste (L : List Pieza) : total (lista L)=total L := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    change total (abre d++lista L)=precio d+total L
    cases d with
    | una _ _ => simp only [abre,List.cons_append,List.nil_append,total,ih]
    | dos r s =>
      rw [abre];split
      · rename_i e
        simp only [List.cons_append,List.nil_append,total,precio,ih,←add_assoc,mitad e.1 e.2]
      simp only [List.cons_append,List.nil_append,total,ih]

theorem tritos_iguales (t : largo L=largo K) (h : lee L x z) (g : lee K y w)
    (v : x=y ∨ z=w) : total L=total K := by
  have p := (CodexBExtremosUnicos.o_iguales_o_disjuntas t h g v).2.2.1
  rw [←coste L,←coste K,p]

end CodexBPrecioDeLectura
#print axioms CodexBPrecioDeLectura.mitad
#print axioms CodexBPrecioDeLectura.coste
#print axioms CodexBPrecioDeLectura.tritos_iguales
