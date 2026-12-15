/- Tritonas. Se compara primero el tiempo desde H hasta {1,2}.
   A igualdad de tiempo se conserva la menor pareja del mismo corte. -/
import UltimoIntercambio
namespace TresMarcas.Ultimo
open IgualdadIdentitaria Salidas Intercambios QuinceMenos Orden

def Coincide (h j x z : Nat) :=
  (iterar h x=iterar j z ∧ iterar h (3*x+2)=iterar j (3*z+2)) ∨
  (iterar h x=iterar j (3*z+2) ∧ iterar h (3*x+2)=iterar j z)

def Corto (h x : Nat) :=
  2<iterar h x ∧ 2<iterar h (3*x+2) ∧
  ∃ z j, 0<z ∧ 3 ∣ z+1 ∧ j<h ∧ Coincide h j x z

def Empate (h x : Nat) := ∃ z<x, S z ∧ Coincide h h x z

def Cerca (h t x : Nat) :=
  iterar (h+t) x≤2 ∨ iterar (h+t) (3*x+2)≤2

theorem conserva {h j x z : Nat} (c : Coincide h j x z) (a : Acuerdo z) : Acuerdo x := by
  rcases c with ⟨e,f⟩|⟨e,f⟩
  · exact (mismo_destino (encuentro e)).trans
      (a.trans (mismo_destino (encuentro f)).symm)
  exact (mismo_destino (encuentro e)).trans
    (Iff.symm a |>.trans (mismo_destino (encuentro f)).symm)

theorem ciclo {v : Nat} (u : v≤2) (k : Nat) : iterar k v≤2 := by
  induction k generalizing v with
  | zero => exact u
  | succ k ih =>
    rw [iterar]
    apply ih
    unfold T
    split <;> omega

theorem cercaDespues {h j x z t : Nat} (c : Coincide h j x z)
    (u : Cerca h t x) : Cerca j t z := by
  unfold Cerca at *
  rw [sumar,sumar] at u ⊢
  rcases c with ⟨e,f⟩|⟨e,f⟩
  · rwa [e,f] at u
  rw [e,f] at u
  exact Or.symm u

theorem prolonga {h j t r x : Nat} (a : Cerca h t x) (l : h+t≤j+r) : Cerca j r x := by
  unfold Cerca
  rw [←Nat.add_sub_of_le l,sumar (h+t),sumar (h+t)]
  exact Or.imp (fun p => ciclo p _) (fun p => ciclo p _) a

theorem parAcuerdo {z h t : Nat} (hz : 0<z) (dv : 3 ∣ z+1) (u : Cerca h t z)
    (ih : ∀ x, S x → Cerca h t x → Acuerdo x) : Acuerdo z := by
  obtain ⟨s,q,x,az,_,ax,hx,par,e⟩ := par_siguiente hz
  by_cases f : x%4=2
  · exact mismo_destino (e.mpr (Intercambios.fusion f))
  have d : 3 ∣ x+1 := by
    cases s with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at az ax; omega
    | succ i => rw [ax,Nat.pow_succ',Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
  have iz := repetir vuelta1 s z q az
  have de := repetir vuelta1 s (3*z+2) (3*q) (by rw [Nat.mul_left_comm,←az]; omega)
  rw [Nat.one_mul] at iz de
  rw [Nat.mul_left_comm] at de
  have c : Coincide s 0 z x := Or.inl ⟨by rw [iterar]; omega,by rw [iterar]; omega⟩
  apply conserva c
  apply ih _ ⟨hx,by omega,d⟩
  have w := cercaDespues (t:=h+t) c (prolonga u (by omega))
  exact prolonga w (by omega)

theorem alcanza {x t : Nat} (e : Tiempo t x) (h : Nat) : Cerca h t x := by
  apply prolonga (h:=0) (t:=t) _ (by omega)
  unfold Cerca
  rw [Nat.zero_add]
  rcases e with a|a <;> omega

theorem dosRelojes (h : Nat) :
    Collatz ↔ ∀ x, S x → ¬Corto h x → ¬Empate h x → Acuerdo x := by
  constructor
  · intro c x s _ _
    exact ⟨fun _ => c _ (by omega),fun _ => c _ s.1⟩
  intro g
  have resuelve : ∀ t x, S x → Cerca h t x → Acuerdo x := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro x
      induction x using Nat.strongRecOn with
      | ind x menor =>
        intro s u
        by_cases eq : Empate h x
        · obtain ⟨z,l,b,c⟩ := eq
          exact conserva c (menor z l b (cercaDespues c u))
        by_cases co : Corto h x
        · obtain ⟨a,b,z,j,hz,dv,lt,c⟩ := co
          have pos : 0<t := by
            unfold Cerca at u
            by_cases e : t=0
            · rw [e,Nat.add_zero] at u; omega
            omega
          apply conserva c
          exact parAcuerdo hz dv (prolonga (cercaDespues c u)
            (j:=h) (r:=t-1) (by omega)) (ih (t-1) (by omega))
        exact g x s co eq
  apply suficiente 0
  intro x s _
  constructor
  · intro a
    obtain ⟨t,b⟩ := uno a
    exact Iff.mp (resuelve t x s (alcanza (Or.inl b) h)) a
  intro a
  obtain ⟨t,b⟩ := uno a
  exact Iff.mpr (resuelve t x s (alcanza (Or.inr b) h)) a

theorem siete (t : Nat) : Corto 7 (92+384*t) := by
  have a := afin (k:=7) (r:=92) (x:=20) (s:=3) (by decide +kernel) 3 t
  have b := afin (k:=7) (r:=278) (x:=59) (s:=3) (by decide +kernel) 9 t
  have c := afin (k:=4) (r:=104) (x:=20) (s:=1) (by decide +kernel) 27 t
  have d := afin (k:=4) (r:=314) (x:=59) (s:=1) (by decide +kernel) 81 t
  change iterar 7 (92+384*t)=20+81*t at a
  change iterar 7 (278+1152*t)=59+243*t at b
  change iterar 4 (104+432*t)=20+81*t at c
  change iterar 4 (314+1296*t)=59+243*t at d
  rw [show 278+1152*t=3*(92+384*t)+2 by omega] at b
  rw [show 314+1296*t=3*(104+432*t)+2 by omega] at d
  exact ⟨by omega,by omega,104+432*t,4,by omega,by omega,by decide,
    Or.inl ⟨a.trans c.symm,b.trans d.symm⟩⟩


def Igual (h x z : Nat) :=
  iterar h x=iterar h z ∧ Reinicios.peso h x=Reinicios.peso h z ∧
  iterar h (3*x+2)=iterar h (3*z+2) ∧ Reinicios.peso h (3*x+2)=Reinicios.peso h (3*z+2)

theorem traslada {h x z : Nat} (e : Igual h x z) (b : Nat) :
    Igual h (x+2^h*b) (z+2^h*b) := by
  obtain ⟨a,c,d,f⟩ := e
  have t (w : Nat) : 3*(w+2^h*b)+2=3*w+2+2^h*(3*b) := by
    rw [Nat.mul_add,Nat.mul_left_comm 3 (2^h)]; omega
  unfold Igual
  rw [t,t, (Reinicios.alzar h x b).1,(Reinicios.alzar h z b).1,
    (Reinicios.alzar h x b).2,(Reinicios.alzar h z b).2,
    (Reinicios.alzar h (3*x+2) (3*b)).1,(Reinicios.alzar h (3*z+2) (3*b)).1,
    (Reinicios.alzar h (3*x+2) (3*b)).2,(Reinicios.alzar h (3*z+2) (3*b)).2,
    a,c,d,f]
  exact ⟨rfl,rfl,rfl,rfl⟩

def Primera (h x : Nat) := ¬∃ z<x, S z ∧ Igual h x z

theorem primeras (h : Nat) :
    Collatz ↔ ∀ x, S x → ¬Corto h x → Primera h x → Acuerdo x := by
  constructor
  · intro c x s _ _
    exact ⟨fun _ => c _ (by omega),fun _ => c _ s.1⟩
  intro g
  apply (dosRelojes h).mpr
  intro x s co em
  apply g x s co
  rintro ⟨z,l,b,a,_,d,_⟩
  exact em ⟨z,l,b,Or.inl ⟨a,d⟩⟩

theorem catorce (t : Nat) : ¬Primera 14 (7700+49152*t) := by
  intro p
  apply p
  refine ⟨7688+49152*t,by omega,⟨by omega,by omega,by omega⟩,?_⟩
  have e : Igual 14 7700 7688 := by unfold Igual; decide +kernel
  have f := traslada e (3*t)
  rwa [←Nat.mul_assoc,show 2^14*3=49152 by decide] at f

theorem minimas :
    Collatz ↔ ∀ x, S x → (∀ h, Primera h x) → Derecha x := by
  constructor
  · intro c x _ _ _
    exact c _ (by omega)
  intro g
  have todas : ∀ x, S x → Derecha x := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro s u
      by_cases p : ∀ h, Primera h x
      · exact g x s p u
      apply Classical.byContradiction
      intro neg
      apply p
      rintro h ⟨z,l,b,a,_,d,_⟩
      exact neg ((mismo_destino (encuentro d)).mpr
        (ih z l b ((mismo_destino (encuentro a)).mp u)))
  exact suficienteDerecha 0 (fun x s _ => todas x s)

def Bloque (h x : Nat) :=
  ∀ r t u, x=r+2^h*(3*t) → r<3*2^h → u<r → S u → ¬Igual h r u

theorem primeraBloque {h x : Nat} (hh : 2≤h) (p : Primera h x) : Bloque h x := by
  rintro r t u rfl _ lt ⟨hu,par,dv⟩ e
  have cuatro : 4 ∣ 2^h*(3*t) := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 hh) _
  have tres : 3 ∣ 2^h*(3*t) := by rw [Nat.mul_left_comm]; exact Nat.dvd_mul_right _ _
  exact p ⟨u+2^h*(3*t),by omega,⟨by omega,by omega,by omega⟩,traslada e _⟩

theorem porBloques (h : Nat) (hh : 2≤h) :
    Collatz ↔ ∀ x, S x → ¬Corto h x → Bloque h x → Acuerdo x := by
  constructor
  · intro c x s _ _
    exact ⟨fun _ => c _ (by omega),fun _ => c _ s.1⟩
  intro g
  exact (primeras h).mpr (fun x s e p => g x s e (primeraBloque hh p))

theorem todosBloques :
    Collatz ↔ ∀ x, S x → (∀ h, 2≤h → Bloque h x) → Derecha x := by
  constructor
  · intro c x _ _ _
    exact c _ (by omega)
  intro g
  exact minimas.mpr (fun x s p => g x s (fun h hh => primeraBloque hh (p h)))

theorem plazoVariable (d : Nat → Nat) :
    Collatz ↔ ∀ x, S x → Bloque (2+d x) x → Derecha x := by
  constructor
  · intro c x _ _ _
    exact c _ (by omega)
  intro g
  exact todosBloques.mpr (fun x s p => g x s (p _ (by omega)))

#print axioms plazoVariable
#print axioms porBloques
#print axioms todosBloques
#print axioms minimas
#print axioms parAcuerdo
#print axioms dosRelojes
#print axioms siete
#print axioms traslada
#print axioms primeras
#print axioms catorce
end TresMarcas.Ultimo
