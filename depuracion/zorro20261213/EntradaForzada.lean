/- La barrera se aplica con la fuente del sumidero conocido en el
   corte. Si rige para todos, toda ampliación requiere una entrada. -/
import BarreraVisitas
namespace VisitasSalida
open Salidas VecinasPrefijo TerminalesHuella RedHuellas FuenteTerminal
open ComponenteTerminal SumideroTerminal OrdenHuellas
variable {L H J K n s t x y z i j b : Nat}

structure Fondo (L H x n s : Nat) : Prop where
  pertenece : Red L H x s
  fuente : Fuente n s
  falta : ¬Usado L H (24*n+17)

theorem encuentro (f : Fondo L H x n s) (p : Admite L x) :
    ∃ K, Encuentro x n K := by
  have g : 0<s := by have := (valor f.fuente).2; omega
  have a := ProlongacionTotal.alcanzaSumidero p f.pertenece g f.fuente.2
    ((ausencia elegir f.fuente).mpr f.falta)
  obtain ⟨i,u⟩ := (VisitaFuente.preciso f.fuente).mp a
  obtain ⟨K,_,e,w⟩ := RaicesGrafo.minimo (P:=fun k => iterar k x=27*n+20) u
  exact ⟨K,e,w⟩

theorem desdeCorte (f : Fondo L H x n s) (p : Admite L x)
    (q : Encuentro x n K) (l : Lista x H K (b+2))
    (h : i≤H+3*b+3) : Dentro L H x (iterar i x) := by
  intro t a
  apply Classical.byContradiction
  intro w
  have o := f.pertenece.unir f.pertenece.vuelta
  obtain ⟨m,r,g⟩ := SincroniaHuellas.primera (z:=x) ⟨p,o⟩ a w
  obtain ⟨u,c,e,y⟩ := SalidaTerminal.sumidero g.1
  have z := SumideroTerminal.unica selector (by have := (valor c).2; omega) c.2
    ((ausencia elegir c).mpr y) (by have := (valor f.fuente).2; omega) f.fuente.2
    ((ausencia elegir f.fuente).mpr f.falta) (e.vuelta.unir f.pertenece)
  have := indice c (z.symm ▸ f.fuente)
  subst r
  exact w (barrera g q l i h t a)

def Entrada (L H J x : Nat) :=
  ∃ z t, Admite L z ∧ ¬Red L H x z ∧ Hojas J z t ∧ Red L H x t

theorem conserva (r : ∀ z, Miembro L H x z → ∀ t, Hojas J z t → Red L H x t)
    (u : ¬Entrada L H J x) (w : Red L J y z) :
    Red L H x y ↔ Red L H x z := by
  induction w with
  | vuelta _ ih => exact ih.symm
  | unir _ _ i j => exact i.trans j
  | @hoja k y t h q g =>
    have a : Admite L y := ⟨k,h,q⟩
    exact ⟨fun p => r y ⟨a,p⟩ t g,
      fun p => Classical.byContradiction fun v => u ⟨y,t,a,v,g,p⟩⟩

theorem entrada (f : Fondo L H x n s)
    (d : ∀ z, Miembro L H x z → ∃ K, Encuentro z n K ∧ Lista z H K (b+2))
    (h : J≤H+3*b+3) (w : Red L J x y) (p : ¬Red L H x y) :
    Entrada L H J x := by
  apply Classical.byContradiction
  intro u
  have r : ∀ z, Miembro L H x z → ∀ t, Hojas J z t → Red L H x t := by
    rintro z a t ⟨i,v,q⟩
    have j : Fondo L H z n s := ⟨a.2.vuelta.unir f.pertenece,f.fuente,f.falta⟩
    obtain ⟨K,e,l⟩ := d z a
    exact a.2.unir (desdeCorte j a.1 e l (show i≤H+3*b+3 by omega) t q)
  exact p ((conserva r u w).mp (f.pertenece.unir f.pertenece.vuelta))

end VisitasSalida
#print axioms VisitasSalida.encuentro
#print axioms VisitasSalida.desdeCorte
#print axioms VisitasSalida.entrada
