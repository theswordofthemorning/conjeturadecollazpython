/- Fecha de salida exacta para una componente con llegada conocida.
   Al liberar todos los índices se obtiene una reducción de la llegada. -/
import ParesTerminales
namespace SalidaExacta
open Salidas Copa VecinasPrefijo TerminalesHuella FuenteTerminal RedHuellas
open ComponenteTerminal SumideroTerminal SalidaTerminal ParesTerminales

variable {L H a b n s t x : Nat} {e : Nat → Nat}

theorem avance (f : Selector e) (p : Flecha L H e s t) (q : Llega s) :
    Llega t ∧ E t<E s := by
  obtain ⟨k,_,r,rfl⟩ := p
  exact disminuye q r (f _ (by omega))

theorem fondo (f : Selector e) (p : Hacia L H e s t) (q : Llega t) : E s≤E t := by
  induction p with
  | fin => exact Nat.le_refl _
  | paso g _ ih =>
    obtain ⟨h,r⟩ := avance f g q
    exact Nat.le_trans (ih h) (Nat.le_of_lt r)

theorem termina (f : Selector e) (p : Llega t) :
    ∃ s, SinFlecha L H e s ∧ Hacia L H e s t := by
  suffices ∀ d a, E a=d → Llega a → ∃ s, SinFlecha L H e s ∧ Hacia L H e s a from
    this _ t rfl p
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro a rfl h
    by_cases u : SinFlecha L H e a
    · exact ⟨_,u,.fin⟩
    obtain ⟨b,g⟩ := Classical.byContradiction (fun y : ¬∃ b, Flecha L H e a b =>
      u fun b z => y ⟨b,z⟩)
    obtain ⟨r,k⟩ := avance f g h
    obtain ⟨s,w,j⟩ := ih _ k b rfl r
    exact ⟨s,w,.paso g j⟩

theorem fuera (p : Reduce a n) (u : Dentro L H x a) (v : ¬Usado L H (24*n+17))
    (h : Llega x) (q : Hoja (18*n+13) t) : ¬Red L H x t := by
  intro j
  obtain ⟨s,g⟩ := hay (a:=16*n+11) (by omega)
  have y : Fuente n s := g
  have l := (valor y).2
  have i := u s ((forma p).1 s y)
  have r := (mismo_fin (reunion i)).mp h
  obtain ⟨w,d⟩ := disminuye r y q
  have o := orientada selector (by omega) g.2 ((ausencia elegir y).mpr v) (j.vuelta.unir i)
  have z := (cota (by omega : 0<18*n+13) (Classical.choose_spec q.1)).1
  rw [fija selector z q.2] at o
  exact Nat.not_le_of_lt d (fondo selector o w)

theorem exacta (p : Reduce a n) (u : Dentro L H x a) (h : Llega x) :
    Dentro L H x (T a) ↔ Usado L H (24*n+17) := by
  refine ⟨fun q => Classical.byContradiction (fun v => ?_),incorporar p u⟩
  obtain ⟨t,g⟩ := hay (a:=18*n+13) (by omega)
  exact fuera p u v h g (q t (((forma p).2 t).mpr (Or.inr g)))

theorem reconocer (d : Dentro L H x a) (u : 0<a) (h : Llega x)
    (v : Red L H x s) (g : 0<s) (p : Terminal s) (c : SinFlecha L H elegir s) :
    ¬Dentro L H x (T a) ↔ ∃ n, Reduce a n ∧ Fuente n s := by
  constructor
  · intro z
    have nueva : FechasTerminales.Nueva a := by
      apply Classical.byContradiction
      intro b
      exact z fun r l => d r (Classical.byContradiction fun t => b ⟨r,l,t⟩)
    obtain ⟨n,q⟩ := SalidaTerminal.existe u nueva
    obtain ⟨t,i,j,o⟩ := sumidero (show Sale L H x a n from ⟨d,z,q⟩)
    have lt := (valor i).2
    have w := SumideroTerminal.unica selector g p c (by omega) i.2
      ((ausencia elegir i).mpr o) (v.vuelta.unir j)
    exact ⟨n,q,w.symm ▸ i⟩
  rintro ⟨n,q,i⟩ b
  exact (ausencia elegir i).mp c ((exacta q d h).mp b)

#print axioms reconocer

inductive Termina (e : Nat → Nat) : Nat → Prop where
  | uno : Termina e 1
  | salto {n s : Nat} : Fuente n s → Termina e (e (18*n+13)) → Termina e s

theorem haciaUno (f : Selector e) (h : Llega s) (g : 0<s) (t : Terminal s) : Termina e s := by
  suffices ∀ d a, E a=d → Llega a → 0<a → Terminal a → Termina e a from this _ s rfl h g t
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro a rfl m p q
    by_cases u : a=1
    · subst a; exact .uno
    obtain ⟨n,w⟩ := corresponde p q u
    have y := f (18*n+13) (by omega)
    obtain ⟨l,c⟩ := disminuye m w y
    have b := (cota (by omega : 0<18*n+13) (Classical.choose_spec y.1)).1
    exact .salto w (ih _ c _ rfl l b y.2)

theorem regresar (f : Selector e) (p : Termina e s) : Llega s := by
  induction p with
  | uno => exact ⟨0,rfl⟩
  | @salto n a r _ ih =>
    have y := f (18*n+13) (by omega)
    have unirR : Ruta (24*n+17) a := unir (TerminalesHuella.uno (ramaR n)) r.1
    have unirD : Ruta (24*n+17) (e (18*n+13)) := unir (TerminalesHuella.uno (ramaD n)) y.1
    have i := HuellaPrefijo.recorrer (Classical.choose_spec unirR)
    have j := HuellaPrefijo.recorrer (Classical.choose_spec unirD)
    exact (mismo_fin i).mp ((mismo_fin j).mpr ih)

theorem reduccion (f : Selector e) (g : 0<x) : Llega x ↔ Termina e (e x) := by
  have y := f x g
  have b := (cota g (Classical.choose_spec y.1)).1
  rw [mismo_fin (HuellaPrefijo.recorrer (Classical.choose_spec y.1))]
  exact ⟨fun h => haciaUno f h b y.2,regresar f⟩

#print axioms termina
#print axioms fuera
#print axioms exacta
#print axioms reduccion
end SalidaExacta
