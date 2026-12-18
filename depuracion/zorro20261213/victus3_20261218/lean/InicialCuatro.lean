import RedondeoCuatro

/-! Comprobación de los inicios que el argumento de precio no cubre.
Una fecha s de visita con dos impares cubre por propagación la cola.
Hasta i-1 se verifica el tamaño del origen o se excluyen todas las visitas.
Entre i y s se comprueban los candidatos de forma directa. -/
namespace InicialCuatro
open Salidas Reinicios FechaImpar CuatroImpares RedondeoCuatro
set_option maxHeartbeats 5000000

structure Ficha where
  n : Nat
  s : Nat
  m : Nat
  j : Nat
  i : Nat

instance (n h k : Nat) : Decidable (Sirve n h k) := by
  unfold Sirve
  infer_instance

def evaluar (f : Ficha) : Bool :=
  let n := f.n
  let m := f.m
  let t := f.i-1
  decide (f.i≤f.s ∧ f.s≤63) &&
    (if f.s<63 then decide (0<m ∧ m<n ∧ iterar f.j m=iterar f.s n ∧
      peso f.j m ≤ peso f.s n+2) else true) &&
    (if f.i=0 then true else decide (100*(peso t n+1)≤n) ||
      cerrado 90 (peso t n+4) n 0 (iterar t n) 0) &&
    (if f.i=f.s then true else (List.range f.s).all fun h =>
      decide (f.i≤h → Sirve n h (llegada n h) ∧ (h≤32 → Sirve n h (inicio n))))

variable {n h d t : Nat}

theorem extender (lt : t≤h) (g : Llega n t d) : Llega n h d := by
  obtain ⟨m,j,pos,mn,e,pe⟩ := g
  obtain ⟨j',e',p⟩ := IntervaloImpar.prolongar e lt
  exact ⟨m,j',pos,mn,e',by omega⟩

theorem revisada (f : Ficha) (ok : evaluar f=true) (tope : h≤62) : Predice f.n h := by
  simp only [evaluar,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨_,cola⟩,antes⟩,centro⟩ := ok
  by_cases grande : f.s≤h
  · rw [if_pos (by omega), decide_eq_true_eq] at cola
    exact fun _ no => False.elim (no (extender grande ⟨_,_,cola⟩))
  by_cases chica : h<f.i
  · rw [if_neg (by omega),Bool.or_eq_true,decide_eq_true_eq] at antes
    rcases antes with tam|neg
    · have t : h≤f.i-1 := by omega
      have p := junta h (f.i-1-h) f.n
      rw [Nat.add_sub_of_le t] at p
      exact suficiente tope (by omega)
    intro vis
    obtain ⟨m,j,_,mn,eq,pe⟩ := extender (show h≤f.i-1 by omega) vis
    have e : iterar j m=iterar (f.i-1) f.n+0*0 := by omega
    have r := no_menor neg pe e
    omega
  rw [if_neg (by omega)] at centro
  have q := List.all_eq_true.mp centro h (List.mem_range.mpr (by omega))
  exact fun _ _ => of_decide_eq_true q (by omega)

theorem combina {l r : List Ficha} (a : l.all evaluar=true) (b : r.all evaluar=true) :
    (l++r).all evaluar=true := by rw [List.all_append,a,b]; rfl

theorem todas {l : List Ficha} (a : l.all evaluar=true)
    (b : l.map Ficha.n=List.range' 2 6298) (n h : Nat) (hh : h≤62) : Predice n h := by
  by_cases minimo : n<2
  · rintro ⟨m,j,pos,mn,_,_⟩
    omega
  by_cases grande : 6300≤n
  · have := cota_peso h n
    exact suficiente hh (by omega)
  have p : n∈l.map Ficha.n := by
    rw [b,List.mem_range']
    exact ⟨n-2,by omega,by omega⟩
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp p
  exact revisada _ (List.all_eq_true.mp a f hf) hh

theorem equivalencia {k : Nat}
    (w : Llega n h 4 → ¬Llega n h 2 → Sirve n h k) :
    Llega n h 4 ↔ Llega n h 2 ∨ Sirve n h k := by
  constructor
  · intro g
    by_cases c : Llega n h 2
    · exact Or.inl c
    exact Or.inr (w g c)
  rintro (⟨m,j,pos,mn,e,pe⟩|⟨pos,mn,e,pe⟩)
  · exact ⟨m,j,pos,mn,e,by omega⟩
  exact ⟨_,_,pos,mn,e,Nat.le_of_eq pe⟩

end InicialCuatro
#print axioms InicialCuatro.todas
