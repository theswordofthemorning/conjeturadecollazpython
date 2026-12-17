/- Cualquier lado de la componente inicial acaba alcanzando por sí
   solo toda salida de ésta, aunque no se suponga llegada a uno. -/
import OrdenHuellas
import TrasladoBajadas
namespace ProlongacionTotal
open Salidas VecinasPrefijo TerminalesHuella RedHuellas FuenteTerminal
open ComponenteTerminal SumideroTerminal TrasladoBajadas OrdenHuellas
variable {L H x y s t n i j : Nat} {e : Nat → Nat}

theorem rama (p : Fuente n s) (h : Hoja (18*n+13) t) : Alcanza s t := by
  obtain ⟨d,_,u⟩ := fecha p
  exact ⟨d+1,by rw [u]; exact unir (TerminalesHuella.uno (ramaD n)) h.1⟩

theorem sigue (g : 0<x) (f : Selector e) (v : Hacia L H e t s) (a : Alcanza x s) :
    Alcanza x t := by
  induction v with
  | fin => exact a
  | paso r _ ih =>
    obtain ⟨n,_,p,rfl⟩ := r
    exact ih (trans g a (rama p (f _ (by omega))))

theorem alcanzaSumidero (p : Admite L x) (q : Red L H x s)
    (g : 0<s) (h : Terminal s) (r : SinFlecha L H elegir s) : Alcanza x s :=
  sigue (admitePos p) selector (orientada selector g h r q) ⟨0,(selector x (admitePos p)).1⟩

theorem marcaPropia (p : Admite L x) (q : Red L H x s)
    (o : Fuente n s) (r : ¬Usado L H (24*n+17)) :
    ∃ i, H<i ∧ Ruta (iterar i x) (24*n+17) := by
  have h := alcanzaSumidero p q (by have := (valor o).2; omega) o.2 ((ausencia elegir o).mpr r)
  obtain ⟨d,_,u⟩ := fecha o
  obtain ⟨i,a⟩ := trans (admitePos p) h
    (show Alcanza s (24*n+17) from ⟨d+1,by rw [u]; exact mismo _⟩)
  exact ⟨i,Nat.lt_of_not_ge fun z => r ⟨x,i,p,z,a⟩,a⟩

def Total (L H x s : Nat) := Red L H x s ∨ Alcanza x s

theorem avanzar (p : Admite L x) (o : Fuente n s) (a : Total L H x s)
    (b : Hoja (18*n+13) t) : Total L H x t := by
  rcases a with q|q
  · by_cases h : Usado L H (24*n+17)
    · obtain ⟨z,i,⟨k,l,r⟩,j,u⟩ := h
      have c : Red L H z s := .hoja l r ⟨i,j,
        unir u (unir (TerminalesHuella.uno (ramaR n)) o.1),o.2⟩
      have d : Red L H z t := .hoja l r ⟨i,j,
        unir u (unir (TerminalesHuella.uno (ramaD n)) b.1),b.2⟩
      exact .inl (.unir q (.unir c.vuelta d))
    obtain ⟨i,_,v⟩ := marcaPropia p q o h
    exact .inr ⟨i,unir v (unir (TerminalesHuella.uno (ramaD n)) b.1)⟩
  exact .inr (trans (admitePos p) q (rama o b))

theorem iteraciones (p : Admite L x) (q : Admite L y) (a : Red L H x y) (i : Nat) :
    HojasComunes.Cabe (Total L H x) (iterar i y) := by
  induction i with
  | zero => exact fun _ z => .inl (inicial ⟨q,a⟩ _ z)
  | succ i ih =>
    rw [sumar i 1]
    change HojasComunes.Cabe (Total L H x) (T (iterar i y))
    intro t h
    by_cases r : Hoja (iterar i y) t
    · exact ih t r
    obtain ⟨n,w⟩ := SalidaTerminal.existe (positivo (admitePos q) i) ⟨t,h,r⟩
    obtain ⟨s,o⟩ := hay (a:=16*n+11) (by omega)
    exact avanzar p o (ih _ ((SalidaTerminal.forma w).1 _ o))
      ((((SalidaTerminal.forma w).2 t).mp h).resolve_left r)

theorem cualquiera (p : Admite L x) (q : Admite L y) (a : Red L H x y)
    (r : Terminal t) : Total L H x t ↔ Total L H y t := by
  constructor
  · rintro (u|⟨i,u⟩)
    · exact .inl (.unir a.vuelta u)
    exact iteraciones q p a.vuelta i _ ⟨u,r⟩
  rintro (u|⟨i,u⟩)
  · exact .inl (.unir a u)
  exact iteraciones p q a i _ ⟨u,r⟩

end ProlongacionTotal
#print axioms ProlongacionTotal.marcaPropia
#print axioms ProlongacionTotal.cualquiera
