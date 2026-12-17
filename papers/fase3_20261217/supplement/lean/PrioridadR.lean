/- Al tomar primero R, el selector de cada rama se alcanza desde el
   del padre siguiendo flechas activadas por esa misma bajada. -/
import EncuentroFlechas
namespace PrioridadR
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales InversaHuellas
open FuenteTerminal ComponenteTerminal BifurcacionTerminal
open Classical in
noncomputable def inicial (a : Nat) : Nat :=
  if a≤1 then a
  else if a%3=2 then inicial ((2*a-1)/3)
  else if a%4=1 then inicial ((3*a+1)/4)
  else if Baja a (a/2) then inicial (a/2)
  else a
termination_by a
decreasing_by all_goals omega

variable {a b c s : Nat} {P : Nat → Prop}

theorem selector : Selector inicial := by
  intro a g
  induction a using Nat.strongRecOn with
  | ind a ih =>
    have hijo : ∀ {b}, Baja a b → Hoja a (inicial b) := by
      intro b h
      exact FechasTerminales.paso h (ih b (menor g h).2.1 (menor g h).1)
    rw [inicial]
    split
    · exact ⟨mismo _,fun y h => by unfold Baja at h; omega⟩
    split
    · exact hijo (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    split
    · exact hijo (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))
    split
    · exact hijo (by assumption)
    refine ⟨mismo _,?_⟩
    intro y h
    rcases h with h|h|h|h
    · exact (by assumption : ¬Baja a (a/2)) (Or.inl ⟨h.1,rfl⟩)
    · omega
    · omega
    rw [h.2.2.1] at h
    exact (by assumption : ¬Baja a (a/2)) (Or.inr (Or.inr (Or.inr h)))

theorem inversa (h : a%3=2) (d : 3*b+1=2*a) : inicial a=inicial b := by
  rw [inicial,if_neg (by omega : ¬a≤1),if_pos h,show (2*a-1)/3=b by omega]

theorem par (g : 0<a) (h : a%2=0) (r : a%3≠2) : inicial a=inicial (a/2) := by
  have p : Baja a (a/2) := Or.inl ⟨h,rfl⟩
  rw [inicial,if_neg (by omega : ¬a≤1),if_neg r,if_neg (by omega : a%4≠1),if_pos p]

theorem doble (g : a>1) (h : a%4=1) (r : a%3≠2) :
    inicial a=inicial ((3*a+1)/4) := by
  rw [inicial,if_neg (by omega : ¬a≤1),if_neg r,if_pos h]

def Transmite (P : Nat → Prop) (a : Nat) :=
  ∀ n t, Ruta a (24*n+17) → Fuente n t → P t → P (inicial (18*n+13))

theorem bajoR (r : a%3=2 ∧ 3*b+1=2*a) (u : Transmite P a)
    (p : P (inicial b)) (q : ∀ t, Hoja b t → P t) (h : Baja a c) :
    P (inicial c) := by
  have hasta : ∀ {t}, Ruta b t → P (inicial t) := by
    intro t z
    have g := (cota (by omega : 0<b) (Classical.choose_spec z)).1
    have f := selector t g
    exact q _ ⟨unir z f.1,f.2⟩
  rcases h with h|h|h|⟨_,_,eq,v⟩
  · by_cases k : b=1
    · rwa [show c=b by omega]
    exact hasta (uno (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)))
  · let n := a/24
    rcases (show a=24*n+5 ∨ a=24*n+17 by unfold n; omega) with d|d
    · rw [par (a:=c) (by omega) (by omega) (by omega),
          inversa (a:=c/2) (b:=6*n+1) (by omega) (by omega)]
      have f : Ruta b (8*n+1) := by rw [show b=16*n+3 by omega]; exact uno (deTres n)
      apply hasta
      refine unir f ?_
      by_cases z : n=0
      · rw [z]; exact mismo _
      exact uno (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))
    rw [show c=18*n+13 by omega]
    apply u n (inicial b) (by rw [d]; exact mismo _) _ p
    unfold Fuente
    rw [show b=16*n+11 by omega]
    exact selector _ (by omega)
  · rwa [show c=b by omega]
  rw [show a=2*c+1 by omega] at v
  obtain ⟨F,f,m⟩ := mitad.mp v
  have y := (mixto (a:=b) (by omega) f m).1
  rw [inversa (a:=c) (b:=b/2) (by omega) (by omega)]
  exact hasta (uno y)

theorem bajoD (d : a>1 ∧ a%4=1 ∧ 4*b=3*a+1) (r : a%3≠2)
    (p : P (inicial b)) (q : ∀ t, Hoja b t → P t) (h : Baja a c) :
    P (inicial c) := by
  rcases h with h|h|h|⟨_,_,e,F,f,m⟩
  · omega
  · rwa [show c=b by omega]
  · omega
  have v : FinImpar a (3*(a/2+1)) := ⟨1,a/2+1,by omega,by omega,rfl⟩
  have := TerminalesHuella.unico v f
  rw [par (a:=c) (by omega) (by omega) (by omega)]
  have y : Baja b (b/2) := Or.inl ⟨by omega,rfl⟩
  have z : Baja (b/2) (c/2) := Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  exact q _ (FechasTerminales.paso y (FechasTerminales.paso z (selector _ (by omega))))

theorem ramas (g : 0<a) (u : Transmite P a) (p : P (inicial a)) (w : Hoja a s) : P s := by
  induction a using Nat.strongRecOn generalizing s with
  | ind a ih =>
    have aux : ∀ b, Baja a b → P (inicial b) → ∀ t, Hoja b t → P t := by
      intro b h v t z
      have k := menor g h
      exact ih b k.2.1 k.1 (fun n l j => u n l (unir (uno h) j)) v z
    obtain ⟨⟨_,c⟩,t⟩ := w
    cases c with
    | fin =>
      rwa [fija selector g t] at p
    | @paso _ b _ _ f y =>
      refine aux b f ?_ _ ⟨⟨_,y⟩,t⟩
      by_cases r : a%3=2
      · have d : 3*((2*a-1)/3)+1=2*a := by omega
        rw [inversa r d] at p
        exact bajoR ⟨r,d⟩ u p (aux _ (Or.inr (Or.inr (Or.inl ⟨r,d⟩))) p) f
      have k : 1<a := by have := menor g f; omega
      by_cases d : a%4=1
      · have h : a>1 ∧ a%4=1 ∧ 4*((3*a+1)/4)=3*a+1 := ⟨k,d,by omega⟩
        rw [doble k d r] at p
        exact bajoD h r p (aux _ (Or.inr (Or.inl h)) p) f
      have l : b=a/2 := by unfold Baja at f; omega
      subst b
      rwa [inicial,if_neg (by omega : ¬a≤1),if_neg r,if_neg d,if_pos f] at p

end PrioridadR
#print axioms PrioridadR.selector
#print axioms PrioridadR.bajoR
#print axioms PrioridadR.bajoD
#print axioms PrioridadR.ramas
