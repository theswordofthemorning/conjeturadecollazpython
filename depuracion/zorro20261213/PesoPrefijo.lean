/- Una sola órbita de terminales recorrida entre dos fechas calculables.
   La aplicación a todo el plazo usa las entradas pares, incluida la de 2. -/
import PesoRamas
namespace PesoPrefijo
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal PesoFlechas PesoRamas
open ExtremosPrefijo (Tramo)

def activado (H x a : Nat) := ∃ i, i≤H ∧ Ruta (iterar i x) a
def pares (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if iterar i x%2=0 then pares x i+1 else pares x i

noncomputable def inicio (x : Nat) := I x 0
noncomputable def extremo (x H : Nat) := Z (iterar H x) (pares x H)

variable {H x i s n : Nat} {p q : Punto}

theorem cubre (k : i≤H) : Cubre (activado H x) (iterar i x) := fun _ h => ⟨i,k,h⟩

theorem una (g : 0<x) (k : i+1≤H) :
    Avance (activado H x) (I (iterar i x) (pares x i)) (I (iterar (i+1) x) (pares x (i+1))) ∧
    Avance (activado H x) (extremo x i) (extremo x (i+1)) := by
  unfold extremo
  simp only [pares]
  rw [sumar i 1]
  by_cases h : iterar i x%2=0
  · rw [if_pos h]
    have t := positivo g i
    have e : 1<iterar i x := by omega
    have d : iterar 1 (iterar i x)=iterar i x/2 := by
      change T _=_
      unfold T
      rw [if_pos h]
    rw [d,zp t h]
    exact ⟨((reloj t (cubre (H:=H) (by omega : i≤H))).2.2.2 e (Or.inl ⟨h,rfl⟩)).1 _,.cero⟩
  rw [if_neg h]
  have t := positivo g (i+1)
  have u := cubre (x:=x) k
  rw [sumar i 1] at t u
  have d : iterar 1 (iterar i x)%3=2 ∧ 3*iterar i x+1=2*iterar 1 (iterar i x) := by
    change T _%3=2 ∧ _=2*T _
    unfold T
    rw [if_neg h]
    omega
  rw [ir d.1 d.2]
  exact ⟨.cero,((reloj t u).2.1 _ d.1 d.2).2 _⟩

theorem dentro (g : 0<x) (k : i≤H) :
    Avance (activado H x) (inicio x) (I (iterar i x) (pares x i)) ∧
    Avance (activado H x) (extremo x i) (extremo x H) := by
  constructor
  · induction i with
    | zero => exact .cero
    | succ i ih => exact .suma (ih (by omega)) (una g k).1
  suffices ∀ n, i+n≤H → Avance (activado H x) (extremo x i) (extremo x (i+n)) by
    have h := this (H-i) (by omega)
    rwa [show i+(H-i)=H by omega] at h
  intro n
  induction n with
  | zero => exact fun _ => .cero
  | succ n ih =>
    intro h
    exact .suma (ih (by omega)) (una g h).2

theorem completo (g : 0<x) (H : Nat) :
    Avance (activado H x) (inicio x) (extremo x H) :=
  .suma (dentro g (Nat.le_refl H)).1 ((reloj (positivo g H) (cubre (Nat.le_refl H))).1 _)

theorem orden (w : Avance (activado H x) p q) : p.2≤q.2 := by
  induction w with
  | cero => exact Nat.le_refl _
  | uno => exact Nat.le_succ _
  | arco => simp [I]; omega
  | suma _ _ a b => exact Nat.le_trans a b

theorem presupuesto (g : 0<x) (H : Nat) :
    A x≤pares x H+B (iterar H x) := by
  simpa [inicio,extremo,I,Z] using orden (completo g H)

theorem proyectar (w : Avance (activado H x) p q) (j : Hojas H x p.1) :
    Hojas H x q.1 := by
  induction w with
  | cero => exact j
  | uno => exact j
  | @arco n s i u f =>
    obtain ⟨a,k,t⟩ := u
    exact (ExtremosPrefijo.puntas (H:=H) (x:=x) (s:=s) (t:=PrioridadR.inicial (18*n+13))
      ⟨n,a,k,t,f,rfl⟩).2
  | suma _ _ a b => exact b (a j)

theorem exacto (g : 0<x) : Hojas H x s ↔ ∃ i,
    Avance (activado H x) (inicio x) (s,i) ∧ Avance (activado H x) (s,i) (extremo x H) := by
  constructor
  · rintro ⟨j,k,⟨h,f⟩⟩
    obtain ⟨d,a,b⟩ := PesoRamas.ruta (positivo g j) (cubre k) h
    have l := dentro g k
    have t := fin (cota (positivo g j) (Classical.choose_spec h)).1 f (pares x j+d)
    have y := a (pares x j)
    have z := b (pares x j)
    rw [t.1] at y
    rw [t.2] at z
    exact ⟨_,.suma l.1 y,.suma z l.2⟩
  rintro ⟨_,p,_⟩
  exact proyectar p ⟨0,Nat.zero_le _,PrioridadR.selector x g⟩

end PesoPrefijo
#print axioms PesoPrefijo.una
#print axioms PesoPrefijo.completo
#print axioms PesoPrefijo.presupuesto
#print axioms PesoPrefijo.exacto
