/- Las dos salidas de coste dos. En el primer hijo de D o V
   no hay una reducción gratuita R. -/
import FlechaUnitaria
namespace FlechaDoble
open Salidas Copa VecinasPrefijo TerminalesHuella FuenteTerminal PesoFlechas ListaTerminales

def Doble (s t : Nat) := ∃ n, Fuente n s ∧ Terminal t ∧
  (4*t=3*(18*n+13)+1 ∨ 2*t+1=18*n+13)

variable {n s t x i : Nat}

theorem cero (g : 1<x) (a : x%3≠2) : A x=0 ↔ Terminal x := by
  constructor
  · intro h b p
    rw [A,if_neg (by omega : ¬x≤1),if_neg a] at h
    split at h
    · omega
    split at h
    · omega
    rename_i d v
    apply v
    rw [show x/2=b by unfold Baja at p; omega]
    exact p
  intro p
  have e := (fin (by omega) p 0).1
  simp only [I,Prod.mk.injEq,Nat.zero_add] at e
  exact e.2

theorem justo (g : 1<x) (a : x%3≠2) (h : I x i=(t,i)) :
    x=t ∧ Terminal t := by
  have b : A x=0 := by
    have := congrArg Prod.snd h
    change i+A x=i at this
    omega
  have p := (cero g a).mp b
  rw [(fin (by omega) p i).1] at h
  have : x=t := (Prod.mk.inj h).1
  exact ⟨this,this ▸ p⟩

theorem media (g : 1<t) (p : Terminal t) : Baja (2*t+1) ((2*t+1)/2) := by
  obtain ⟨_,F,⟨r,v,a,o,b⟩,c⟩ := ((clase (by omega)).mp p).resolve_left (by omega)
  refine Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl,3*F,⟨r+1,v,?_,o,?_⟩,by omega⟩))
  · rw [Nat.pow_succ',Nat.mul_assoc]; omega
  rw [Nat.pow_succ',Nat.mul_assoc,b]

theorem reloj (n t i : Nat) :
    I (18*n+13) i=(t,i+1) ↔ Terminal t ∧
       (4*t=3*(18*n+13)+1 ∨ 2*t+1=18*n+13) := by
  constructor
  · intro h
    by_cases e : (18*n+13)%4=1
    · rw [idoble (b:=(3*(18*n+13)+1)/4) (by omega) (by omega) e (by omega)] at h
      obtain ⟨b,u⟩ := justo (by omega) (by omega) h
      exact ⟨u,Or.inl (by omega)⟩
    have d : Baja (18*n+13) ((18*n+13)/2) := by
      apply Classical.byContradiction
      intro w
      have v := congrArg Prod.snd h
      change i+A (18*n+13)=i+1 at v
      rw [A,if_neg (by omega : ¬18*n+13≤1),if_neg (by omega : ¬(18*n+13)%3=2),
          if_neg e,if_neg w] at v
      omega
    rw [im (by omega) (by omega) e d] at h
    obtain ⟨b,u⟩ := justo (by omega) (by omega) h
    exact ⟨u,Or.inr (by omega)⟩
  rintro ⟨p,e|e⟩
  · rw [idoble (by omega) (by omega) (by omega) e,(fin (by omega) p _).1]
  have y := (clase (by omega)).mp p
  have o : t%4=3 := by rcases y with y|⟨y,_⟩ <;> omega
  rw [← e,im (by omega) (by omega) (by omega) (media (by omega) p),
      show (2*t+1)/2=t by omega,(fin (by omega) p _).1]

theorem paso (g : 1<s) (p : Terminal s) :
    Paso libre (s,i) (t,i+2) ↔ Doble s t := by
  constructor
  · intro h
    obtain ⟨n,f⟩ := corresponde (by omega) p (by omega)
    have v := ListaTerminales.unico (Paso.real (U:=libre) i trivial f) h
    exact ⟨n,f,(reloj _ _ _).mp v⟩
  rintro ⟨n,f,h⟩
  have v := Paso.real (U:=libre) i trivial f
  rwa [(reloj n t (i+1)).mpr h] at v

end FlechaDoble
#print axioms FlechaDoble.cero
#print axioms FlechaDoble.media
#print axioms FlechaDoble.reloj
#print axioms FlechaDoble.paso
