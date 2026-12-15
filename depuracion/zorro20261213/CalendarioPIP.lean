/- Cada uno de los 26 prefijos PIP comprende una rama PIPP
   y otra PIPI. El reloj de esta última lo fija la racha tras 20. -/
import VeintiseisPIP
namespace RamaImpar.PIP
open Salidas Reinicios Tardia AlturaVecinas
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000
attribute [local irreducible] iterar peso T

theorem prepara {f : Fila} (l : f ∈ filas) :
    0<f.n ∧ f.n<9437184 ∧ peso 20 f.n=13 ∧ iterar 20 f.n<2*f.n ∧
    HayDos f.n 20 ∧ ¬Uniforme f.n 20 ∧ ∀ u, Primera (primerPar f.n+9*2^20*u) 20 := by
  have t := List.all_eq_true.mp tabla f l
  simp only [control,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨p,b,_,_,w,e,a,i,x,m,o,v,j,g,d,y,u,_⟩,z⟩,c⟩ := t
  have h : HayDos f.n 20 := by
    unfold HayDos
    rw [w]
    refine ⟨_,e,⟨_,0,a,i,?_⟩,⟨_,_,m,o,?_,j,g⟩⟩
    · unfold Alcanza
      simp only [peso,iterar,Nat.add_sub_cancel]
      decide
    · omega
  refine ⟨p,b,w,x,h,?_,?_⟩
  · rw [decideArbol p h (K:=18) (r:=f.k) (by rw [w]; decide) d]
    exact soloIdentidad (by omega) c
  · intro t
    constructor
    · apply subeF (by omega)
      apply daDirecta
      rw [u]
      refine ⟨_,0,iterarPos (by omega) _,y,?_⟩
      unfold Alcanza
      simp only [peso,iterar]
      decide
    · intro k hk
      unfold primerImpar at z
      unfold primerPar
      by_cases q : f.n<4718592
      · rw [show (f.n+4718592)%9437184+9*2^20*t=f.n%4718592+9*2^19*(2*t+1) by omega]
        exact soloCentro z _ (by omega)
      · rw [show (f.n+4718592)%9437184+9*2^20*t=f.n%4718592+9*2^19*(2*t) by omega]
        exact soloCentro z _ (by omega)

theorem fecha {n : Nat} (p : 0<n) (w : peso 20 n=13) (x : iterar 20 n<2*n)
    (c : HayDos n 20) (u : ¬Uniforme n 20) (t : Nat) :
    ∃ a z, iterar 20 (n+9*2^20*t)+1=2^a*(3*z) ∧ z%2=1 ∧
      Primera (n+9*2^20*t) (if a=0 then 21 else 22+a) := by
  obtain ⟨y,e,_⟩ := subeDos c t
  obtain ⟨a,z,q,o⟩ := Cimas.quita (show 0<y by omega)
  rw [q,Nat.mul_left_comm] at e
  refine ⟨a,z,e,o,?_⟩
  have f := fechaUniversal p c u e o
  have g : peso 20 (n+9*2^20*t)=13 := by rw [(alzarNueve _ _ _).2,w]
  have prev := unos e
  rw [←Salidas.sumar,Nat.mul_left_comm] at prev
  have odd : (3^a*z)%2=1 := by rw [Nat.mul_mod,imparTres,o]
  have par : iterar (20+a) (n+9*2^20*t)%2=0 := by omega
  by_cases b : a=0
  · subst a
    rw [if_pos rfl]
    change iterar 20 _%2=0 at par
    have d : RelojCero (n+9*2^20*t) 21 := by
      change RelojCero _ (20+1)
      unfold RelojCero
      rw [(ultimo 20 _).1,T,if_pos par,(ultimo 20 _).2,par,g,(alzarNueve _ _ _).1,w]
      constructor
      · omega
      · decide
    refine ⟨(f 1).mpr (Or.inr ⟨rfl,by decide,d⟩),?_⟩
    intro k h r
    have v := (f 0).mp (prolonga r (by omega))
    omega
  rw [if_neg b,show 22+a=20+(a+2) by omega]
  refine ⟨(f _).mpr (Or.inl (Nat.le_refl _)),?_⟩
  intro k h r
  obtain l|⟨_,b',_,g'⟩ := (f (a+1)).mp (prolonga r (by omega))
  · omega
  rw [(ultimo (20+a) _).2,par,sumaPesos,g,
      pesoUnos (show 2^a∣_ from ⟨_,e⟩),show a=1 by omega] at g'
  exact (by decide : ¬3^(13+1+0+2)≤9*2^(20+1+1)) g'

theorem calendario {f : Fila} (l : f ∈ filas) (i : Nat) :
    let n := primerImpar f.n+9*2^19*i
    Primera n 20 ∨ ∃ a z, iterar 20 n+1=2^a*(3*z) ∧ z%2=1 ∧
      Primera n (if a=0 then 21 else 22+a) := by
  obtain ⟨p,b,w,x,c,u,s⟩ := prepara l
  dsimp only [primerImpar]
  by_cases e : f.n%4718592+9*2^19*i=f.n+9*2^20*(i/2)
  · rw [e]
    exact Or.inr (fecha p w x c u _)
  · rw [show f.n%4718592+9*2^19*i=primerPar f.n+9*2^20*(i/2) by unfold primerPar; omega]
    exact Or.inl (s _)

#print axioms prepara
#print axioms fecha
#print axioms calendario
end RamaImpar.PIP
