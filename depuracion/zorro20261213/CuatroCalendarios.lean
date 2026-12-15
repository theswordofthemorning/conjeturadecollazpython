/- Cada índice decide la primera fecha. Si sólo queda PI y no hubo
   descenso temprano, el menor es único en esa primera fecha. -/
import CalendarioExtremo
namespace RamaImpar.Tardia
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
attribute [local irreducible] iterar peso T

theorem temprano {f : Inicio} (l : f ∈ inicios) (t : Nat) (b : f.h=23)
    (p : iterar f.h (f.n+9*2^f.h*t)%2=0) :
    RelojCero (f.n+9*2^f.h*t) (f.h+1) := by
  have v := List.all_eq_true.mp cuatro _ l
  simp only [revisa,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,e⟩,_⟩,_⟩ := v
  obtain ⟨_,x,c⟩ := e.resolve_right (by omega)
  unfold RelojCero
  rw [(ultimo f.h _).1,(ultimo f.h _).2,p,T,if_pos p,(alzarNueve _ _ _).1,
    (alzarNueve _ _ _).2,Nat.add_zero]
  have g := Nat.mul_le_mul_right t c
  rw [Nat.pow_succ 2 f.h] at g
  rw [b] at x c g ⊢
  omega

theorem cuatroFechas {f : Inicio} (l : f ∈ inicios) {a z t : Nat}
    (e : iterar f.h (f.n+9*2^f.h*t)+1=2^a*(3*z)) (o : z%2=1) :
    let n := f.n+9*2^f.h*t
    let h := f.h+a
    if f.h=23 ∧ a=0 then Primera n (h+1) else
      Primera n (h+2) ∧ (iterar h n%4=2 → ∀ m j, 0<m → m<n →
        Alcanza (h+2) (peso (h+2) n+2) (iterar (h+2) n) m j →
        9*m=8*n+7 ∧ j=h+2+3) := by
  dsimp only
  obtain ⟨p,c,u,r⟩ := baseCuatro l
  have d : 2^a∣iterar f.h (f.n+9*2^f.h*t)+1 := ⟨_,e⟩
  have v := fechaUniversal p c u e o
  have q := unos e
  rw [←Salidas.sumar,Nat.mul_left_comm] at q
  have odd : (3^a*z)%2=1 := by rw [Nat.mul_mod,imparTres,o]
  have par : iterar (f.h+a) (f.n+9*2^f.h*t)%2=0 := by omega
  split
  next b =>
    obtain ⟨w,rfl⟩ := b
    have y := temprano l t w par
    refine ⟨(v 1).mpr (Or.inr ⟨rfl,by decide,y⟩),?_⟩
    intro h a' f'
    have := (v 0).mp (prolonga f' (by omega))
    omega
  next b =>
    have z1 := cuestaSalida l d b
    have no : ¬Directa (f.n+9*2^f.h*t) (f.h+a+1) := by
      intro f'
      have g := (v (a+1)).mp (prolonga f' (by omega))
      obtain _|⟨_,_,_,y⟩ := g
      · omega
      rw [(ultimo (f.h+a) _).2,par,Nat.add_zero] at y
      omega
    refine ⟨⟨?_,fun _ k f' => no (prolonga f' (by omega))⟩,?_⟩
    · rw [Nat.add_assoc]
      exact (v _).mpr (Or.inl (Nat.le_refl _))
    · intro x m j mp ml g
      exact cuandoPI (by omega) (r t a d) (q:=iterar (f.h+a) (f.n+9*2^f.h*t)/4)
        (by omega) z1 no mp ml g

theorem todoIndice {f : Inicio} (l : f ∈ inicios) (t : Nat) :
    ∃ a z, iterar f.h (f.n+9*2^f.h*t)+1=2^a*(3*z) ∧ z%2=1 ∧
      Primera (f.n+9*2^f.h*t) (if f.h=23 ∧ a=0 then f.h+a+1 else f.h+a+2) := by
  obtain ⟨y,g,_⟩ := subeDos (baseCuatro l).2.1 t
  obtain ⟨a,z,v,o⟩ := Cimas.quita (show 0<y by omega)
  rw [v,Nat.mul_left_comm] at g
  have q := cuatroFechas l g o
  dsimp only at q
  refine ⟨a,z,g,o,?_⟩
  split
  next b => rw [if_pos b] at q; exact q
  next b => rw [if_neg b] at q; exact q.1

#print axioms temprano
#print axioms cuatroFechas
#print axioms todoIndice
end RamaImpar.Tardia
