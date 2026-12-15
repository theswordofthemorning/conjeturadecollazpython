/- Tritonas. Si sólo un miembro del par llega a uno, un enlace hacia
   otra pareja de S acorta su tiempo de llegada, sin comparar alturas. -/
import DescensoMarcas
namespace TresMarcas.Ultimo
open IgualdadIdentitaria Salidas QuinceMenos Intercambios Orden Treinta

def S (x : Nat) := 0<x ∧ x%4=0 ∧ 3 ∣ x+1

def Adelanta (x z : Nat) :=
  ∃ i j, j<i ∧ 2<iterar i x ∧ iterar i x=iterar j z

def Pasa (x z : Nat) :=
  (Adelanta x z ∧ Adelanta (3*x+2) (3*z+2)) ∨
  (Adelanta x (3*z+2) ∧ Adelanta (3*x+2) z)

def Acuerdo (x : Nat) := LlegaA1 x ↔ LlegaA1 (3*x+2)

def Tiempo (h x : Nat) := iterar h x=1 ∨ iterar h (3*x+2)=1

theorem uno {n : Nat} (l : LlegaA1 n) : ∃ t, iterar t n=1 := by
  obtain ⟨h,b⟩ := l
  induction h using Nat.strongRecOn generalizing n with
  | ind h ih =>
    cases h with
    | zero => exact ⟨0,b⟩
    | succ h =>
      rw [show h+1=1+h by omega,camino_suma] at b
      change camino h (IgualdadIdentitaria.paso n)=1 at b
      rcases Nat.mod_two_eq_zero_or_one n with p|p
      · rw [paso_par p] at b
        obtain ⟨i,a⟩ := ih h (by omega) b
        exact ⟨i+1,by rw [iterar,Salidas.paso (n/2) (by omega),a]⟩
      rw [paso_impar p] at b
      cases h with
      | zero => simp only [camino] at b; omega
      | succ h =>
        rw [show h+1=1+h by omega,camino_suma] at b
        change camino h (IgualdadIdentitaria.paso (3*n+1))=1 at b
        rw [paso_par (by omega : (3*n+1)%2=0)] at b
        obtain ⟨i,a⟩ := ih h (by omega) b
        exact ⟨i+1,by rw [iterar,Salidas.paso ((3*n+1)/2) (by omega),a]⟩

theorem reduce {u v t : Nat} (p : Adelanta u v) (h : iterar t u=1) :
    ∃ r<t, iterar r v=1 := by
  obtain ⟨i,j,lt,b,e⟩ := p
  have a : i<t := by
    apply Nat.lt_of_not_ge
    intro g
    have c : ∀ k, iterar k 1=1 ∨ iterar k 1=2 := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [sumar]
        rcases ih with w|w <;> rw [w] <;> decide
    have w := c (i-t)
    have f : iterar i u=iterar (i-t) 1 := by
      rw [←h,←sumar,Nat.add_sub_of_le g]
    omega
  exact ⟨j+(t-i),by omega,by rw [sumar,←e,←sumar,Nat.add_sub_of_le (by omega : i≤t),h]⟩

theorem acorta {x z h : Nat} (p : Pasa x z) (e : Tiempo h x) :
    ∃ t<h, Tiempo t z := by
  rcases p with ⟨a,b⟩|⟨a,b⟩ <;> rcases e with e|e
  · obtain ⟨t,l,r⟩ := reduce a e
    exact ⟨t,l,Or.inl r⟩
  · obtain ⟨t,l,r⟩ := reduce b e
    exact ⟨t,l,Or.inr r⟩
  · obtain ⟨t,l,r⟩ := reduce a e
    exact ⟨t,l,Or.inr r⟩
  · obtain ⟨t,l,r⟩ := reduce b e
    exact ⟨t,l,Or.inl r⟩

theorem destino {x z : Nat} (p : Adelanta x z) : LlegaA1 x ↔ LlegaA1 z := by
  obtain ⟨_,_,_,_,e⟩ := p
  exact mismo_destino (encuentro e)

theorem hereda {x z : Nat} (p : Pasa x z) (h : Acuerdo z) : Acuerdo x := by
  rcases p with ⟨a,b⟩|⟨a,b⟩
  · exact (destino a).trans (h.trans (destino b).symm)
  exact (destino a).trans (Iff.symm h |>.trans (destino b).symm)

def Derecha (x : Nat) := LlegaA1 x → LlegaA1 (3*x+2)

theorem suficienteDerecha (D : Nat) (h : ∀ x, S x → Persiste D x → Derecha x) : Collatz := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n=1
    · subst n
      exact ⟨0,rfl⟩
    by_cases hc : n%12=3 ∨ n%12=7
    case neg =>
      obtain ⟨m,p,u,r⟩ := ley_fuera_de_3_y_7 n (by omega) (by omega) (by omega)
      exact (mismo_destino r).mpr (ih m u p)
    let z := n/2
    have hz : 0<z := by unfold z; omega
    obtain ⟨s,q,x,az,_,ax,hx,par,_⟩ := par_siguiente hz
    have dv : 3 ∣ x+1 := by
      cases s with
      | zero => simp only [Nat.pow_zero,Nat.one_mul] at az ax; unfold z at az; omega
      | succ i => rw [ax,Nat.pow_succ',Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
    have b := repetir vuelta1 s z q az
    rw [Nat.one_mul,←ax] at b
    have zx := adelante s z
    rw [show iterar s z=x by omega] at zx
    have lx := (mismo_destino zx).mp (ih z (by unfold z; omega) hz)
    have g : n+1=2^(s+1)*q := by rw [Nat.pow_succ',Nat.mul_assoc,←az]; unfold z; omega
    have u := repetir vuelta1 (s+1) n q g
    rw [Nat.one_mul,Nat.pow_succ',Nat.mul_assoc,←ax] at u
    have nx := adelante (s+1) n
    rw [show iterar (s+1) n=3*x+2 by omega] at nx

    by_cases f : x%4=2
    · exact (mismo_destino nx).mpr ((mismo_destino (Intercambios.fusion f)).mp lx)
    by_cases bajo : ∃ i≤D, iterar i (3*x+2)<n
    · obtain ⟨i,_,lt⟩ := bajo
      exact (mismo_destino (identicos_trans nx (adelante i _))).mpr
        (ih _ lt (positivo i _ (by omega)))
    have q3 : q%3≠0 := by
      intro e
      obtain ⟨t,r⟩ := Nat.dvd_of_mod_eq_zero e
      rw [r,Nat.mul_left_comm] at az
      unfold z at az
      omega
    refine (mismo_destino nx).mpr (h x ⟨hx,by omega,dv⟩ ⟨s,q,ax,q3,?_⟩ lx)
    intro i hi
    have u := Nat.le_of_not_gt (fun lt => bajo ⟨i,hi,lt⟩)
    omega

theorem suficiente (D : Nat) (h : ∀ x, S x → Persiste D x → Acuerdo x) : Collatz :=
  suficienteDerecha D (fun x s p => Iff.mp (h x s p))

theorem reduccion (D : Nat) (A I : Nat → Prop)
    (salta : ∀ x, S x → A x → Acuerdo x ∨ ∃ z, S z ∧ I z ∧ Pasa x z) :
    Collatz ↔ ∀ x, S x → ¬A x → (I x ∨ Persiste D x) → Acuerdo x := by
  constructor
  · intro c x s _ _
    exact ⟨fun _ => c _ (by omega),fun _ => c _ s.1⟩
  intro g
  have resuelve : ∀ t x, S x → (I x ∨ Persiste D x) → Tiempo t x → Acuerdo x := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro x s entrada e
      by_cases a : A x
      · rcases salta x s a with f|⟨z,b,i,p⟩
        · exact f
        obtain ⟨r,l,h⟩ := acorta p e
        exact hereda p (ih r l z b (Or.inl i) h)
      exact g x s a entrada
  apply suficiente D
  intro x s u
  constructor
  · intro h
    obtain ⟨i,a⟩ := uno h
    exact Iff.mp (resuelve i x s (Or.inr u) (Or.inl a)) h
  intro h
  obtain ⟨i,a⟩ := uno h
  exact Iff.mpr (resuelve i x s (Or.inr u) (Or.inr a)) h

theorem terminal :
    Collatz ↔ ∀ x, S x → (¬∃ z, S z ∧ Pasa x z) → Acuerdo x := by
  simpa only [true_or,true_implies] using
    (reduccion 0 (fun x => ∃ z, S z ∧ Pasa x z) (fun _ => True)
      (by rintro x _ ⟨z,b,p⟩; exact Or.inr ⟨z,b,trivial,p⟩))

theorem treintaPasos {x y : Nat} (fila : Filas x y) :
    0<y ∧ 3 ∣ y+1 ∧ ∃ l>0, iterar l x=3*y+2 ∧ iterar l (3*x+2)=y := by
  obtain ⟨l,r,v,d,t,b,rfl,rfl⟩ := fila
  have h := List.all_eq_true.mp control _ b
  simp only [valida,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hv,_⟩,a⟩,p⟩,c⟩,q⟩,_⟩ := h
  have hechos : datos.all (fun f => 0<f.1 && f.2.2.1%3==2) = true := by decide +kernel
  have u := List.all_eq_true.mp hechos _ b
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at u
  refine ⟨by omega,?_,l,u.1,?_,?_⟩
  · rw [Nat.pow_succ',Nat.mul_assoc]; omega
  · have i := afin (k:=l) (r:=r) ⟨a,p⟩ 1 t
    rw [Nat.mul_one,Nat.mul_one,Nat.pow_succ',Nat.mul_assoc 3] at i
    rw [i,Nat.mul_add]
    omega
  · have i := afin (k:=l) (r:=3*r+2) ⟨c,q⟩ 3 t
    rw [show 3*(r+2^l*t)+2=3*r+2+2^l*3*t by
      rw [Nat.mul_add,Nat.mul_left_comm 3 (2^l),←Nat.mul_assoc (2^l)]; omega]
    rw [i,Nat.pow_succ]

theorem normaliza {x y l : Nat} (hl : 0<l) (hy : 0<y)
    (r : 3 ∣ y+1 ∨ y%4≠0)
    (a : iterar l x=3*y+2) (b : iterar l (3*x+2)=y) :
    Acuerdo x ∨ ∃ z, S z ∧ Mueve y z ∧ Pasa x z := by
  obtain ⟨s,q,z,ay,_,az,hz,par,eq⟩ := par_siguiente hy
  by_cases f : z%4=2
  · exact Or.inl (mismo_destino ((intercambia a b).mpr (eq.mpr (Intercambios.fusion f))))
  have dv : 3 ∣ z+1 := by
    cases s with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at ay az; omega
    | succ i => rw [az,Nat.pow_succ',Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
  have iz := repetir vuelta1 s y q ay
  have de := repetir vuelta1 s (3*y+2) (3*q) (by rw [Nat.mul_left_comm,←ay]; omega)
  rw [Nat.one_mul] at iz de
  rw [Nat.mul_left_comm] at de
  have u : iterar (l+s) x=3*z+2 := by rw [sumar,a]; omega
  have v : iterar (l+s) (3*x+2)=z := by rw [sumar,b]; omega
  exact Or.inr ⟨z,⟨hz,by omega,dv⟩,⟨s,q,ay,az⟩,
    Or.inr ⟨⟨l+s,0,by omega,by omega,u⟩,⟨l+s,0,by omega,by omega,v⟩⟩⟩

theorem sinTreinta (D : Nat) :
    Collatz ↔ ∀ x, S x → (¬∃ y, Filas x y) → (Imagen x ∨ Persiste D x) → Acuerdo x := by
  apply reduccion D (fun x => ∃ y, Filas x y) Imagen
  rintro x s ⟨y,f⟩
  obtain ⟨hy,dv,l,hl,a,b⟩ := treintaPasos f
  rcases normaliza hl hy (Or.inl dv) a b with h|⟨z,u,m,p⟩
  · exact Or.inl h
  exact Or.inr ⟨z,u,⟨x,y,f,s.2.2,m⟩,p⟩

#print axioms uno
#print axioms acorta
#print axioms suficienteDerecha
#print axioms suficiente
#print axioms reduccion
#print axioms terminal
#print axioms normaliza
#print axioms sinTreinta
end TresMarcas.Ultimo
