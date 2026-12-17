/- Extremo final. P y D tienen prioridad, luego V y por último R.
   Se conservan las flechas trazadas con el selector inicial. -/
import PrioridadR
namespace UltimaHoja
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales InversaHuellas
open FuenteTerminal ComponenteTerminal PrioridadR
open Classical in
noncomputable def ultima (a : Nat) : Nat :=
  if a≤1 then a
  else if a%4=1 then ultima ((3*a+1)/4)
  else if Baja a (a/2) then ultima (a/2)
  else if a%3=2 then ultima ((2*a-1)/3)
  else a
termination_by a
decreasing_by all_goals omega

variable {a b c s : Nat} {P : Nat → Prop}

theorem selector : Selector ultima := by
  intro a g
  induction a using Nat.strongRecOn with
  | ind a ih =>
    have hijo : ∀ {b}, Baja a b → Hoja a (ultima b) := by
      intro b h
      exact FechasTerminales.paso h (ih b (menor g h).2.1 (menor g h).1)
    rw [ultima]
    split
    · exact ⟨mismo _,fun y h => by unfold Baja at h; omega⟩
    split
    · exact hijo (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))
    split
    · exact hijo (by assumption)
    split
    · exact hijo (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    refine ⟨mismo _,?_⟩
    intro y h
    rcases h with h|h|h|h
    · exact (by assumption : ¬Baja a (a/2)) (Or.inl ⟨h.1,rfl⟩)
    · omega
    · omega
    rw [h.2.2.1] at h
    exact (by assumption : ¬Baja a (a/2)) (Or.inr (Or.inr (Or.inr h)))

theorem media (g : 1<a) (h : a%4≠1) (p : Baja a (a/2)) : ultima a=ultima (a/2) := by
  rw [ultima,if_neg (by omega : ¬a≤1),if_neg h,if_pos p]

theorem par (g : 0<a) (h : a%2=0) : ultima a=ultima (a/2) :=
  media (by omega) (by omega) (Or.inl ⟨h,rfl⟩)

theorem doble (g : a%4=1) (h : 4*b=3*a+1) : ultima a=ultima b := by
  by_cases z : a=1
  · rw [show b=a by omega]
  rw [ultima,if_neg (by omega : ¬a≤1),if_pos g,show (3*a+1)/4=b by omega]

theorem hereda (u : Transmite P a) (z : Ruta a b) : Transmite P b :=
  fun n t f => u n t (unir z f)

def Resto (P : Nat → Prop) (a : Nat) :=
  ∀ {b c}, Ruta a b → b<a → Baja b c → P (ultima c) → P (ultima b)

theorem desdeR (r : a%3=2 ∧ 3*b+1=2*a) (u : Transmite P a)
    (ih : Resto P a) (p : P (ultima b)) : P (ultima a) := by
  by_cases e : a%2=0
  · rw [par (by omega : 0<a) e,← doble (a:=b) (b:=a/2) (by omega) (by omega)]
    exact p
  by_cases d : a%4=1
  · let n := a/24
    rcases (show a=24*n+5 ∨ a=24*n+17 by unfold n; omega) with l|l
    · rw [doble d (b:=18*n+4) (by omega),par (a:=18*n+4) (by omega) (by omega),
          show (18*n+4)/2=9*n+2 by omega]
      have x : Ruta a (9*n+2) := by
        refine unir (uno (b:=18*n+4) (Or.inr (Or.inl ⟨by omega,d,by omega⟩))) ?_
        exact uno (Or.inl ⟨by omega,by omega⟩)
      rw [show b=16*n+3 by omega,
          media (a:=16*n+3) (by omega) (by omega) (by
            rw [show (16*n+3)/2=8*n+1 by omega]; exact deTres n),
          show (16*n+3)/2=8*n+1 by omega,
          doble (a:=8*n+1) (b:=6*n+1) (by omega) (by omega)] at p
      exact ih x (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))) p
    rw [doble d (b:=18*n+13) (by omega)]
    have z : Ruta a (24*n+17) := by rw [l]; exact mismo _
    have v : Fuente n (ultima b) := by
      unfold Fuente
      rw [show b=16*n+11 by omega]
      exact selector _ (by omega)
    have w := hereda u (unir z (uno (ramaD n)))
    exact ramas (by omega) w (u n _ z v p) (selector _ (by omega))
  by_cases k : Baja a (a/2)
  · have v : ∃ F, FinImpar (2*(a/2)+1) F ∧ F%4=1 := by
      rw [show 2*(a/2)+1=a by omega]
      rcases k with m|m|m|m
      · omega
      · omega
      · omega
      exact m.2.2.2
    obtain ⟨F,f,m⟩ := mitad.mp v
    obtain ⟨x,y⟩ := mixto (a:=b) (by omega) f m
    rw [media (by omega : 1<b) (by omega) x] at p
    rw [media (by omega : 1<a) d k]
    exact ih (uno k) (by omega) y p
  rw [ultima,if_neg (by omega : ¬a≤1),if_neg d,if_neg k,if_pos r.1,
      show (2*a-1)/3=b by omega]
  exact p

theorem subir (g : 0<a) (u : Transmite P a) (l : Baja a b) (p : P (ultima b)) :
    P (ultima a) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    have j : Resto P a := by
      intro m n w y h
      exact ih m y (cota g (Classical.choose_spec w)).1 (hereda u w) h
    rcases l with e|d|r|⟨k,h,rfl,F,f,m⟩
    · rwa [par g e.1,← e.2]
    · rwa [doble d.2.1 d.2.2]
    · exact desdeR r u j p
    by_cases d : a%4=1
    · have v : FinImpar a (3*(a/2+1)) := ⟨1,a/2+1,by omega,by omega,rfl⟩
      have := TerminalesHuella.unico v f
      let c := (3*a+1)/4
      have ec : 4*c=3*a+1 := by unfold c; omega
      have x : Ruta a (c/2) :=
        unir (uno (b:=c) (Or.inr (Or.inl ⟨k,d,ec⟩))) (uno (Or.inl ⟨by omega,rfl⟩))
      rw [doble d ec,par (a:=c) (by omega) (by omega)]
      rw [par (a:=a/2) (by omega) (by omega)] at p
      exact j x (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))) p
    rwa [media k d (Or.inr (Or.inr (Or.inr ⟨k,h,rfl,F,f,m⟩)))]

theorem final (g : 0<a) (u : Transmite P a) (w : Hoja a s) (p : P s) :
    P (ultima a) := by
  obtain ⟨⟨_,t⟩,h⟩ := w
  induction t with
  | fin => rwa [fija selector g h]
  | paso l _ ih =>
    exact subir g u l (ih (menor g l).1 (hereda u (uno l)) p h)

end UltimaHoja
#print axioms UltimaHoja.selector
#print axioms UltimaHoja.desdeR
#print axioms UltimaHoja.subir
#print axioms UltimaHoja.final
