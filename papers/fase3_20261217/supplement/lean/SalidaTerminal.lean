/- La primera salida de una componente fuerza el mismo índice n para
   todos los lados de esa componente que salgan. -/
import SumideroTerminal
import VentanaRed
namespace SalidaTerminal
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal RedHuellas
open FechasTerminales ComponenteTerminal SumideroTerminal RaicesGrafo

inductive Reduce : Nat → Nat → Prop where
  | once (n : Nat) : Reduce (16*n+11) n
  | veintitres (n : Nat) : Reduce (32*n+23) n
  | tres {k n : Nat} : Reduce (6*k+1) n → Reduce (16*k+3) n

theorem existe {a : Nat} (g : 0<a) (h : Nueva a) : ∃ n, Reduce a n := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases FechasTerminales.necesaria g h with v|v|⟨k,rfl,q⟩
    · have w := Reduce.once (a/16)
      rw [show 16*(a/16)+11=a by omega] at w
      exact ⟨_,w⟩
    · have w := Reduce.veintitres (a/32)
      rw [show 32*(a/32)+23=a by omega] at w
      exact ⟨_,w⟩
    obtain ⟨n,p⟩ := ih (6*k+1) (by omega) (by omega) q
    exact ⟨n,.tres p⟩

theorem divide (n t : Nat) :
    Hoja (24*n+17) t ↔ Fuente n t ∨ Hoja (18*n+13) t := by
  constructor
  · intro p
    obtain ⟨b,r,h⟩ := abrir (ramaR n) p
    have e : b=16*n+11 ∨ b=18*n+13 := by
      rcases r with r|r|r|⟨_,_,_,F,f,z⟩
      · omega
      · omega
      · omega
      have y : FinImpar (24*n+17) (36*n+27) := ⟨1,12*n+9,by omega,by omega,by omega⟩
      have := unico y f
      omega
    rcases e with rfl|rfl
    · exact Or.inl h
    exact Or.inr h
  rintro (p|p)
  · exact FechasTerminales.paso (ramaR n) p
  exact FechasTerminales.paso (ramaD n) p

theorem mitad (n : Nat) : Baja (32*n+23) (16*n+11) :=
  Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,27*(4*n+3),
    ⟨3,4*n+3,by omega,by omega,rfl⟩,by omega⟩))

theorem segunda (n t : Nat) :
    Hoja (T (32*n+23)) t ↔ Hoja (32*n+23) t ∨ Hoja (18*n+13) t := by
  have r : Baja (48*n+35) (32*n+23) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  have v : Baja (48*n+35) (24*n+17) :=
    Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,9*(12*n+9),
      ⟨2,12*n+9,by omega,by omega,rfl⟩,by omega⟩))
  rw [show T (32*n+23)=48*n+35 by unfold T; split <;> omega]
  constructor
  · intro p
    obtain ⟨b,f,y⟩ := abrir r p
    rcases (show b=32*n+23 ∨ b=24*n+17 by unfold Baja at f; omega) with rfl|rfl
    · exact Or.inl y
    rcases (divide n t).mp y with j|j
    · exact Or.inl (FechasTerminales.paso (mitad n) j)
    exact Or.inr j
  rintro (h|h)
  · exact FechasTerminales.paso r h
  exact FechasTerminales.paso v ((divide n t).mpr (Or.inr h))

theorem forma {a n : Nat} (p : Reduce a n) :
    (∀ s, Fuente n s → Hoja a s) ∧
    (∀ t, Hoja (T a) t ↔ Hoja a t ∨ Hoja (18*n+13) t) := by
  induction p with
  | once n =>
    refine ⟨fun _ v => v,fun t => ?_⟩
    rw [show T (16*n+11)=24*n+17 by unfold T; split <;> omega]
    exact divide n t
  | veintitres n =>
    exact ⟨fun _ v => FechasTerminales.paso (mitad n) v,segunda n⟩
  | @tres k n _ ih =>
    have subir : ∀ s, Hoja (6*k+1) s → Hoja (16*k+3) s :=
      fun s v => FechasTerminales.paso (deTres k) (dobleD (by omega) (by omega) v)
    refine ⟨fun s v => subir s (ih.1 s v),fun t => ?_⟩
    rw [tercera k,ih.2]
    exact ⟨fun h => h.elim Or.inl (Or.imp (subir t) id),
      fun h => h.elim Or.inl (fun w => Or.inr (Or.inr w))⟩

theorem incorporar {L H a n x : Nat} (p : Reduce a n) (u : Dentro L H x a)
    (v : Usado L H (24*n+17)) : Dentro L H x (T a) := by
  obtain ⟨s,g⟩ := hay (a:=16*n+11) (by omega)
  obtain ⟨z,i,⟨l,h,r⟩,j,t⟩ := v
  have q : Red L H z s := .hoja h r ⟨i,j,unir t (unir (TerminalesHuella.uno (ramaR n)) g.1),g.2⟩
  have b := (u s ((forma p).1 s g)).unir q.vuelta
  intro c y
  rcases ((forma p).2 c).mp y with w|w
  · exact u c w
  exact b.unir (.hoja h r ⟨i,j,unir t (unir (TerminalesHuella.uno (ramaD n)) w.1),w.2⟩)

def Sale (L H x a n : Nat) :=
  Dentro L H x a ∧ ¬Dentro L H x (T a) ∧ Reduce a n

theorem sumidero {L H x a n : Nat} (p : Sale L H x a n) :
    ∃ s, Fuente n s ∧ Red L H x s ∧ ¬Usado L H (24*n+17) := by
  obtain ⟨s,g⟩ := hay (a:=16*n+11) (by omega)
  exact ⟨s,g,p.1 s ((forma p.2.2).1 s g),fun v => p.2.1 (incorporar p.2.2 p.1 v)⟩

theorem mismoIndice {L H x y a b n m : Nat} (r : Red L H x y)
    (p : Sale L H x a n) (q : Sale L H y b m) : n=m := by
  obtain ⟨s,g,u,h⟩ := sumidero p
  obtain ⟨t,f,v,j⟩ := sumidero q
  have sg := (valor g).2
  have tg := (valor f).2
  have eq := SumideroTerminal.unica selector (by omega) g.2 ((ausencia elegir g).mpr h)
    (by omega) f.2 ((ausencia elegir f).mpr j) (u.vuelta.unir (r.unir v))
  exact indice g (eq.symm ▸ f)

theorem primera {k L H x j : Nat} (p : Lado k x) (u : k<L)
    (r : ¬BajaIndice k L H x) (t : 2*iterar j x+1<9*k+2) :
    ∃ i n, H≤i ∧ i<j ∧ Sale L H x (iterar i x) n ∧ ¬Usado L H (24*n+17) := by
  have f : VentanaRed.Fuera L H x j := fun d => r (pequeno u d (libre p j) t)
  obtain ⟨i,g,a,c,w,b,_⟩ := VentanaRed.corte u p f
  obtain ⟨n,y⟩ := existe (positivo (positivoLado p) i) b
  unfold VentanaRed.Fuera at w
  rw [sumar i 1] at w
  exact ⟨i,n,g,a,⟨c,w,y⟩,fun z => w (incorporar y c z)⟩

#print axioms existe
#print axioms forma
#print axioms incorporar
#print axioms mismoIndice
#print axioms primera
end SalidaTerminal
