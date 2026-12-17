/- Se puede recorrer la órbita sin consultar las bajadas de las fechas.
   Sólo hacen falta el primer punto y la hora final. -/
import PesoPrefijo
namespace ListaTerminales
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal PesoFlechas PesoPrefijo

def libre (_ : Nat) := True
inductive Paso (U : Nat → Prop) : Punto → Punto → Prop where
  | espera (i) : Paso U (1,i) (1,i+1)
  | real {n s} (i) : U (24*n+17) → Fuente n s → Paso U (s,i) (I (18*n+13) (i+1))

variable {U V : Nat → Prop} {p q r : Punto} {H x s n : Nat}

theorem abrir (h : Avance U p q) : p=q ∨ ∃ t, Paso U p t ∧ Avance U t q := by
  induction h with
  | cero => exact Or.inl rfl
  | uno => exact Or.inr ⟨_,.espera _,.cero⟩
  | arco i u f => exact Or.inr ⟨_,.real i u f,.cero⟩
  | suma _ b ih ij =>
    rcases ih with rfl|⟨t,f,k⟩
    · exact ij
    exact Or.inr ⟨t,f,.suma k b⟩

theorem unico (a : Paso V p q) (b : Paso U p r) : q=r := by
  cases a with
  | espera =>
    cases b with
    | espera => rfl
    | real _ _ f => have := (valor f).2; omega
  | real _ _ f =>
    cases b with
    | espera => have := (valor f).2; omega
    | real _ _ g => rw [indice f g]

theorem cotas (a : Paso V p q) : p.2<q.2 := by
  cases a with
  | espera => exact Nat.lt_succ_self _
  | real => simp [I]; omega

theorem unPaso (a : Paso V p q) (b : Avance U p r) (k : q.2≤r.2) :
    Avance U p q ∧ Avance U q r := by
  rcases abrir b with e|⟨t,g,w⟩
  · have := cotas a
    rw [← e] at k
    omega
  rw [unico a g]
  refine ⟨?_,w⟩
  cases g with
  | espera => exact .uno _
  | real _ u f => exact .arco _ u f

theorem orden {a b : Punto} (v : Avance V a b) : a.2≤b.2 := by
  induction v with
  | cero => exact Nat.le_refl _
  | uno => exact Nat.le_succ _
  | arco => simp [I]; omega
  | suma _ _ i j => exact Nat.le_trans i j

theorem recortar (a : Avance V p q) (b : Avance U p r) (k : q.2≤r.2) :
    Avance U p q ∧ Avance U q r := by
  induction a with
  | cero => exact ⟨.cero,b⟩
  | uno => exact unPaso (Paso.espera (U:=V) _) b k
  | arco _ u f => exact unPaso (.real _ u f) b k
  | suma _ c ih ij =>
    obtain ⟨l,m⟩ := ih b (Nat.le_trans (orden c) k)
    obtain ⟨y,z⟩ := ij m k
    exact ⟨.suma l y,z⟩

theorem quitar (a : Avance U p q) : Avance libre p q := by
  induction a with
  | cero => exact .cero
  | uno => exact .uno _
  | arco _ _ f => exact .arco _ trivial f
  | suma _ _ i j => exact .suma i j

theorem hojas (g : 0<x) : Hojas H x s ↔
    ∃ i, Avance libre (inicio x) (s,i) ∧ i≤pares x H+B (iterar H x) := by
  rw [PesoPrefijo.exacto g]
  constructor
  · rintro ⟨i,a,b⟩
    exact ⟨i,quitar a,orden b⟩
  rintro ⟨i,a,k⟩
  exact ⟨i,recortar a (completo g H) k⟩

theorem fuentes (g : 0<x) : activado H x (24*n+17) ↔
    ∃ s i, Fuente n s ∧ Avance libre (inicio x) (s,i) ∧ i<pares x H+B (iterar H x) := by
  constructor
  · rintro ⟨j,k,h⟩
    have l := dentro g k
    have m := cubre (x:=x) k
    obtain ⟨d,a,b⟩ := PesoRamas.ruta (positivo g j) m h
    let i := pares x j+d
    let t := PrioridadR.inicial (16*n+11)
    have f : Fuente n t := PrioridadR.selector _ (by omega)
    have v : Cubre (activado H x) (24*n+17) := fun _ p => m _ (unir h p)
    have u := (PesoRamas.reloj (by omega) (bajar v (ramaR n))).1 i
    have z : B (16*n+11)=0 := soloR (by omega) (marca n) (by omega)
    have o : A (16*n+11)=0 := by
      have y := orden u
      simp [I,Z,z] at y
      omega
    have initial : Avance (activado H x) (inicio x) (t,i) := by
      have q := a (pares x j)
      rw [ir (a:=24*n+17) (b:=16*n+11) (by omega) (by omega)] at q
      have e : I (16*n+11) i=(t,i) := by simp only [I,t,o,Nat.add_zero]
      rw [← e]
      exact .suma l.1 q
    have y := b (pares x j)
    rw [zd (a:=24*n+17) (b:=18*n+13) (by omega) (by omega) (by omega)] at y
    have c := orden (Avance.suma y l.2)
    change i+1+B (18*n+13)≤pares x H+B (iterar H x) at c
    exact ⟨t,i,f,quitar initial,by omega⟩
  rintro ⟨t,i,f,a,k⟩
  have w := (recortar a (completo g H) (Nat.le_of_lt k)).2
  rcases abrir w with e|⟨_,m,_⟩
  · have y := congrArg Prod.snd e
    change i=pares x H+B (iterar H x) at y
    omega
  cases m with
  | espera => have := (valor f).2; omega
  | real _ u v => rw [indice f v]; exact u

end ListaTerminales
#print axioms ListaTerminales.unico
#print axioms ListaTerminales.recortar
#print axioms ListaTerminales.hojas
#print axioms ListaTerminales.fuentes
