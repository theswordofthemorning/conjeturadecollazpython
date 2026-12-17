/- Primeras dos bajadas de pago desde d=18n+13.
   Normalizar por R después de cada bajada. -/
import FlechaDoble
namespace CapasEntrantes
open VecinasPrefijo TerminalesHuella PesoFlechas FlechaDoble

def Primera (n x : Nat) := 4*x=3*(18*n+13)+1 ∨
  (2*x+1=18*n+13 ∧ x%2=1 ∧ ∃ F, FinImpar x F ∧ F%4=3)

def Segunda (n t : Nat) := 16*t=9*(18*n+13)+7 ∨ (4*t+1=18*n+13 ∧ t%2=1) ∨
  (8*t+3=3*(18*n+13) ∧ t%2=1 ∧ t%8≠5) ∨ (8*t+1=3*(18*n+13) ∧ t%2=1)

variable {n x t i j : Nat}

theorem opciones (g : 1<x) (a : x%3≠2) (h : I x i=(t,j)) (u : i<j) :
    x%4=1 ∨ Baja x (x/2) := by
  by_cases d : x%4=1
  · exact Or.inl d
  by_cases p : Baja x (x/2)
  · exact Or.inr p
  have e := congrArg Prod.snd h
  change i+A x=j at e
  rw [A,if_neg (by omega : ¬x≤1),if_neg a,if_neg d,if_neg p] at e
  omega

theorem mediaImpar (_a : x%3≠2) (z : x%4=3) (d : Baja x (x/2)) :
    ∃ F, FinImpar (x/2) F ∧ F%4=3 := by
  obtain ⟨F,f,o⟩ := existe (x/2)
  have b : FinImpar x (3*F) := by
    obtain ⟨r,v,g,w,rfl⟩ := f
    exact ⟨r+1,v,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,w,
      by rw [Nat.pow_succ',Nat.mul_assoc]⟩
  rcases d with d|d|d|⟨_,_,_,G,p,v⟩
  · omega
  · omega
  · omega
  have := unico b p
  exact ⟨F,f,by omega⟩

theorem primera (h : I (18*n+13) i=(t,j)) (u : i<j) :
    ∃ x, Primera n x ∧ I x (i+1)=(t,j) := by
  rcases opciones (by omega) (by omega) h u with d|p
  · rw [idoble (b:=(3*(18*n+13)+1)/4) (by omega) (by omega) d (by omega)] at h
    exact ⟨_,Or.inl (by omega),h⟩
  by_cases d : (18*n+13)%4=1
  · rw [idoble (b:=(3*(18*n+13)+1)/4) (by omega) (by omega) d (by omega)] at h
    exact ⟨_,Or.inl (by omega),h⟩
  rw [im (by omega) (by omega) d p] at h
  exact ⟨_,Or.inr ⟨by omega,by omega,mediaImpar (by omega) (by omega) p⟩,h⟩

theorem parD (d : 4*x=3*(18*n+13)+1) (p : x%2=0) (i : Nat) :
    I x i=I ((18*n+13)/4) (i+1) := by
  rw [ip (by omega) (by omega) p,ir (b:=(18*n+13)/4) (by omega) (by omega)]

theorem noCinco {F : Nat} (p : FinImpar x F) (o : F%4=3) : x%8≠5 := by
  intro a
  have := unico p (show FinImpar x (3*((x+1)/2)) from ⟨1,(x+1)/2,by omega,by omega,rfl⟩)
  omega

theorem despuesD (h : I x i=(t,j)) (u : i<j) (d : 4*x=3*(18*n+13)+1) :
    ∃ y, Segunda n y ∧ I y (i+1)=(t,j) := by
  by_cases p : x%2=0
  · rw [parD d p] at h
    exact ⟨_,Or.inr (Or.inl ⟨by omega,by omega⟩),h⟩
  by_cases g : x%4=1
  · rw [idoble (b:=(3*x+1)/4) (by omega) (by omega) g (by omega)] at h
    exact ⟨_,Or.inl (by omega),h⟩
  have a := (opciones (by omega) (by omega) h u).resolve_left g
  obtain ⟨_,f,v⟩ := mediaImpar (by omega) (by omega) a
  rw [im (by omega) (by omega) g a] at h
  exact ⟨_,Or.inr (Or.inr (Or.inl ⟨by omega,by omega,noCinco f v⟩)),h⟩

theorem segunda (h : I x i=(t,j)) (u : i<j) (w : Primera n x) :
    ∃ y, Segunda n y ∧ I y (i+1)=(t,j) := by
  rcases w with d|⟨d,o,F,f,v⟩
  · exact despuesD h u d
  have g : x%4=1 := by
    rcases opciones (by omega) (by omega) h u with e|e
    · exact e
    rcases e with e|e|e|⟨_,_,_,G,p,b⟩
    · omega
    · omega
    · omega
    have := unico f p
    omega
  have l := unico f (show FinImpar x (3*((x+1)/2)) from ⟨1,(x+1)/2,by omega,by omega,rfl⟩)
  rw [idoble (b:=(3*x+1)/4) (by omega) (by omega) g (by omega)] at h
  exact ⟨_,Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)),h⟩

theorem normal (w : Segunda n x) : 1<x ∧ x%3≠2 := by unfold Segunda at w; omega

theorem dos (h : I (18*n+13) i=(t,i+2)) : Segunda n t ∧ Terminal t := by
  obtain ⟨x,b,e⟩ := primera h (by omega)
  obtain ⟨y,w,g⟩ := segunda e (by omega) b
  obtain ⟨a,p⟩ := justo (normal w).1 (normal w).2 g
  exact ⟨a ▸ w,p⟩

end CapasEntrantes
#print axioms CapasEntrantes.primera
#print axioms CapasEntrantes.segunda
#print axioms CapasEntrantes.dos
