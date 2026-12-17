/- Una preimagen de coste a lo sumo seis para todo terminal mayor que uno.
   La V final sólo hace falta para los terminales congruentes con 1 módulo 3. -/
import UmbralEntrante
namespace SeisEntrante
open Salidas Copa VecinasPrefijo TerminalesHuella PesoFlechas FuenteTerminal
open ListaTerminales UmbralEntrante
variable {n s t x i : Nat}

theorem dpr (a : x%3≠1) (o : x%2=1) (i : Nat) :
    I (4*x+1) i=I x (i+2) := by
  rw [idoble (b:=3*x+1) (by omega) (by omega) (by omega) (by omega),
      ip (by omega) (by omega) (by omega),ir (b:=x) (by omega) (by omega)]

theorem dosR (o : t%4=3) (i : Nat) : I (24*t+13) i=I t (i+4) := by
  rw [show 24*t+13=4*(6*t+3)+1 by omega,
      dpr (by omega) (by omega),show 6*t+3=4*((3*t+1)/2)+1 by omega,
      dpr (by omega) (by omega),ir (b:=t) (by omega) (by omega)]

theorem entrada (g : 1<t) (h : Terminal t) (i : Nat) :
    (t%3=0 ∧ I (18*(4*t/3)+13) (i+1)=(t,i+5)) ∨
    (t%3=1 ∧ I (18*(4*(2*t+1)/3)+13) (i+1)=(t,i+6)) := by
  obtain ⟨b,_⟩ := ((clase (by omega)).mp h).resolve_left (by omega)
  by_cases a : t%3=0
  · left
    refine ⟨a,?_⟩
    rw [show 18*(4*t/3)+13=24*t+13 by omega,dosR (by omega),(fin (by omega) h _).1]
  right
  refine ⟨by omega,?_⟩
  rw [show 18*(4*(2*t+1)/3)+13=24*(2*t+1)+13 by omega,dosR (by omega),
      v g h (by omega) (by omega)]

theorem fuente (n : Nat) : ∃ s, 1<s ∧ Fuente n s := by
  obtain ⟨s,f⟩ := hay (by omega : 0<16*n+11)
  have := (valor f).2
  exact ⟨s,by omega,f⟩

theorem universal (g : 1<t) (h : Terminal t) (i : Nat) :
    ∃ s j, 1<s ∧ Terminal s ∧ j≤i+6 ∧ Paso libre (s,i) (t,j) := by
  have y (n j : Nat) (p : I (18*n+13) (i+1)=(t,j)) (k : j≤i+6) :
      ∃ s j, 1<s ∧ Terminal s ∧ j≤i+6 ∧ Paso libre (s,i) (t,j) := by
    obtain ⟨s,b,f⟩ := fuente n
    exact ⟨s,j,b,f.2,k,p ▸ Paso.real (U:=libre) i trivial f⟩
  rcases entrada g h i with ⟨_,p⟩|⟨_,p⟩ <;> exact y _ _ p (by omega)

theorem choque (h : Terminal 39) (i : Nat) :
    ∃ s x, 1<s ∧ 1<x ∧ s≠x ∧ Paso libre (s,i) (39,i+3) ∧ Paso libre (x,i) (39,i+4) := by
  obtain ⟨s,g,f⟩ := fuente 8
  obtain ⟨x,b,l⟩ := fuente 11
  have a := Paso.real (U:=libre) i trivial f
  have c := Paso.real (U:=libre) i trivial l
  rw [realiza (by unfold CapasEntrantes.Segunda; decide : CapasEntrantes.Segunda 8 39) h] at a
  rw [vd (t:=79) (by decide) (by decide) (by decide),show 79=2*39+1 by decide,
      v (by decide) h (by decide) (by decide)] at c
  refine ⟨s,x,g,b,?_,a,c⟩
  intro e
  rw [e] at f
  have := indice f l
  omega

theorem colision (i : Nat) :
    ∃ s x, 1<s ∧ 1<x ∧ s≠x ∧ Paso libre (s,i) (39,i+3) ∧ Paso libre (x,i) (39,i+4) := by
  apply choque
  exact (clase (by decide)).mpr (Or.inr ⟨by decide,135,⟨3,5,by decide,by decide,by decide⟩,by decide⟩)

end SeisEntrante
#print axioms SeisEntrante.dosR
#print axioms SeisEntrante.entrada
#print axioms SeisEntrante.universal
#print axioms SeisEntrante.colision
