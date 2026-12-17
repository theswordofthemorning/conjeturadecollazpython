/- La fecha K-2 es la última que aporta una hoja antigua, salvo
   que el valor común sea periódico y pertenezca a un ciclo no trivial. -/
import SelectorPrimera
namespace UltimaHojaAntigua
open Salidas Copa VecinasPrefijo TerminalesHuella RedHuellas ComponenteTerminal
open SumideroTerminal FuenteTerminal TrasladoBajadas VisitaFuente RetornoFuente
variable {L H x y z s t n m i j k : Nat}

theorem vuelve (p : Fuente n s) (q : Red L H x s)
    (h : ¬Usado L H (24*n+17)) (r : Red L H x t)
    (g : 0<t) (u : Terminal t) (a : Alcanza (18*n+13) t) :
    Periodico (Z n) := by
  have f := orientada selector (by have := (valor p).2; omega) p.2
    ((SumideroTerminal.ausencia elegir p).mpr h) (r.vuelta.unir q)
  rw [fija selector g u] at f
  exact (periodo p).mp (ProlongacionTotal.sigue (by omega) selector f a)

theorem antes (e : T y=Z n) (w : Hoja y t) : Alcanza (18*n+13) t := by
  have v : T (18*n+13)=Z n := Salidas.paso _ (by unfold Z; omega)
  have b : y=18*n+13 ∨ y=2*Z n := by unfold Z T at *; split at e <;> omega
  rcases b with rfl|rfl
  · exact ⟨0,w.1⟩
  have b : Baja (2*Z n) (Z n) := Or.inl ⟨by omega,by omega⟩
  obtain ⟨a,h,u⟩ := FechasTerminales.abrir b w
  have eq : a=Z n := by unfold Baja Z at h; unfold Z; omega
  exact ⟨1,by rw [show iterar 1 (18*n+13)=Z n from v,← eq]; exact u.1⟩

theorem despues (e : iterar (k+2) x=Z n) (g : k<i) (w : Hoja (iterar i x) t) :
    Alcanza (18*n+13) t := by
  by_cases b : i=k+1
  · rw [b] at w
    rw [sumar (k+1) 1] at e
    exact antes e w
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show k+2≤i by omega)
  rw [sumar,e] at w
  exact ⟨l+1,by rw [abrir,Salidas.paso (x:=18*n+13) (Z n) (by unfold Z; omega)]; exact w.1⟩

theorem ultima (u : 0<x) (p : Fuente n s) (q : Red L H x s)
    (h : ¬Usado L H (24*n+17)) (e : iterar (k+2) x=Z n) :
    Hoja (iterar k x) s ∧
    ((∃ i t, k<i ∧ Hoja (iterar i x) t ∧ Red L H x t) ↔ Periodico (Z n)) := by
  have o : Hoja (iterar k x) s := by
    rw [sumar k 2] at e
    exact recupera p (dos.mpr e)
  refine ⟨o,?_,?_⟩
  · rintro ⟨i,t,g,w,r⟩
    exact vuelve p q h r (cota (positivo u i) (Classical.choose_spec w.1)).1 w.2
      (despues e g w)
  rintro ⟨j,r⟩
  have a : iterar (k+1+j+2) x=Z n := by
    rw [show k+1+j+2=k+2+(j+1) by omega,sumar,e,r]
  rw [sumar (k+1+j) 2] at a
  exact ⟨k+1+j,s,by omega,recupera p (dos.mpr a),q⟩

theorem ciclo (p : Fuente n s) (q : Red L H x s) (w : Periodico (Z n)) :
    Ciclica x := by
  have c := suficiente p ((periodo p).mpr w)
  have j := reunion q
  refine ⟨?_,fun h => c.2 ((mismo_fin j).mp h)⟩
  obtain ⟨a,b,r⟩ := j
  obtain ⟨i,k,h,e⟩ := c.1
  refine ⟨a+i,a+k,by omega,?_⟩
  rw [sumar,sumar,r,← sumar,← sumar,Nat.add_comm b i,Nat.add_comm b k,sumar,sumar,e]

end UltimaHojaAntigua
#print axioms UltimaHojaAntigua.ultima
#print axioms UltimaHojaAntigua.ciclo
