/- Pares consumidos por primera llegada a uno. El valor por defecto
   nunca se usa sin demostrar la llegada del argumento. -/
import SalidaTerminal
namespace ParesTerminales
open Salidas Copa VecinasPrefijo TerminalesHuella HuellaPrefijo
open FuenteTerminal

inductive Cuenta : Nat → Nat → Prop where
  | uno : Cuenta 1 0
  | salto {a d : Nat} : 1<a → Cuenta (T a) d →
      Cuenta a (d+(if a%2=0 then 1 else 0))

theorem existe {a : Nat} (h : Llega a) : ∃ d, Cuenta a d := by
  obtain ⟨i,r⟩ := h
  induction i generalizing a with
  | zero =>
    change a=1 at r
    exact ⟨0,r.symm ▸ Cuenta.uno⟩
  | succ i ih =>
    rw [abrir] at r
    by_cases v : a=1
    · subst a; exact ⟨_,.uno⟩
    have u : a≠0 := by
      rintro rfl
      have f : ∀ j, iterar j 0=0 := by
        intro j
        induction j with
        | zero => rfl
        | succ j q => rw [abrir,show T 0=0 by decide,q]
      rw [show T 0=0 by decide,f] at r
      omega
    obtain ⟨d,q⟩ := ih r
    exact ⟨_,.salto (by omega) q⟩

theorem unica {a d j : Nat} (p : Cuenta a d) (q : Cuenta a j) : d=j := by
  induction p generalizing j with
  | uno => cases q with
    | uno => rfl
    | salto g _ => omega
  | salto g _ ih =>
    cases q with
    | uno => omega
    | salto _ h => rw [ih h]

noncomputable def E (a : Nat) : Nat := by
  classical
  exact if h : Llega a then Classical.choose (existe h) else 0

theorem cuenta {a : Nat} (h : Llega a) : Cuenta a (E a) := by
  unfold E
  rw [dif_pos h]
  exact Classical.choose_spec (existe h)

theorem sigue {a : Nat} (h : Llega a) : Llega (T a) :=
  (mismo_fin (Triangulo.camino (a:=a) (b:=T a) 1 rfl)).mp h

theorem paso {a : Nat} (h : Llega a) (g : 1<a) :
    E a=E (T a)+(if a%2=0 then 1 else 0) :=
  unica (cuenta h) (.salto g (cuenta (sigue h)))

theorem par {a : Nat} (h : Llega a) (p : a%2=0) (g : 0<a) :
    E a=E (a/2)+1 := by
  rw [paso h (by omega),if_pos p,show T a=a/2 by unfold T; rw [if_pos p]]

theorem impar {a : Nat} (h : Llega a) (p : a%2=1) : E a≤E (T a) := by
  by_cases z : a=1
  · subst a
    rw [unica (cuenta h) .uno]
    omega
  rw [paso h (by omega),if_neg (by omega)]
  omega

theorem racha {a F : Nat} (h : Llega a) (q : FinImpar a F) :
    Llega (F-1) ∧ E a≤E (F-1) ∧ (3<F → E a=E (F-1)) := by
  obtain ⟨r,u,p,v,rfl⟩ := q
  induction r generalizing a u with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul] at p ⊢
    rw [show u-1=a by omega]
    exact ⟨h,Nat.le_refl _,fun _ => rfl⟩
  | succ r ih =>
    have q : FinImpar a (3^(r+1)*u) := ⟨r+1,u,p,v,rfl⟩
    rw [Nat.pow_succ',Nat.mul_assoc] at p
    have i : a%2=1 := by omega
    have t : T a+1=2^r*(3*u) := by
      rw [Nat.mul_left_comm]
      unfold T
      split <;> omega
    obtain ⟨l,b,c⟩ := ih (sigue h) (3*u) t (by omega)
    rw [Nat.pow_succ,Nat.mul_assoc] at q ⊢
    refine ⟨l,Nat.le_trans (impar h i) b,fun g => ?_⟩
    have z : a≠1 := by
      rintro rfl
      have := TerminalesHuella.unico q (show FinImpar 1 3 from ⟨1,1,rfl,rfl,rfl⟩)
      omega
    rw [paso h (by omega),if_neg (by omega),c g,Nat.add_zero]

theorem comparar {v : Nat} (o : v%4=3) (h : Llega (3*v-1)) (p : Llega (v-1)) :
    E (v-1)<E (3*v-1) := by
  have r : Llega ((3*v-1)/2) := by
    have j := sigue h
    rwa [show T (3*v-1)=(3*v-1)/2 by unfold T; split <;> omega] at j
  have q : Llega ((v-1)/2) := by
    have j := sigue p
    rwa [show T (v-1)=(v-1)/2 by unfold T; split <;> omega] at j
  have b := impar q (by omega)
  rw [show T ((v-1)/2)=(3*v-1)/2/2 by unfold T; split <;> omega] at b
  rw [par p (by omega) (by omega),par h (by omega) (by omega),par r (by omega) (by omega)]
  omega

theorem vecino {a b F : Nat} (h : Llega a) (q : Llega b) (v : a%2=1)
    (j : b=a/2) (p : FinImpar a F) (o : F%4=1) : E b<E a := by
  obtain ⟨r,u,w,z,rfl⟩ := p
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.pow_succ',Nat.mul_assoc] at w o
    have x : FinImpar b (3^r*u) := ⟨r,u,by omega,z,rfl⟩
    have y : FinImpar a (3*(3^r*u)) := ⟨r+1,u,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,
      z,by rw [Nat.pow_succ',Nat.mul_assoc]⟩
    obtain ⟨k,_,i⟩ := racha h y
    obtain ⟨l,m,_⟩ := racha q x
    have d := comparar (v:=3^r*u) (by omega) k l
    rw [i (by omega)]
    omega

theorem baja {a b : Nat} (h : Llega a) (p : Baja a b) : Llega b ∧ E b≤E a := by
  have q := (mismo_fin (VecinasPrefijo.junta p)).mp h
  have g : 0<a := by
    have v := cuenta h
    generalize E a = m at v
    cases v <;> omega
  refine ⟨q,?_⟩
  rcases p with ⟨c,rfl⟩|⟨z,c,f⟩|⟨c,f⟩|⟨_,v,j,F,p,o⟩
  · rw [par h c g]; omega
  · have l : T a=2*b := Salidas.paso _ (Or.inr ⟨by omega,by omega⟩)
    have r := sigue h
    rw [l] at r
    rw [paso h z,if_neg (by omega),l,par r (by omega) (by omega),show 2*b/2=b by omega]
    omega
  · have r := impar q (by omega)
    rwa [show T b=a by unfold T; split <;> omega] at r
  exact Nat.le_of_lt (vecino h q v j p o)

theorem cadena {a b : Nat} (h : Llega a) (p : Ruta a b) : Llega b ∧ E b≤E a := by
  obtain ⟨n,q⟩ := p
  induction q with
  | fin => exact ⟨h,Nat.le_refl _⟩
  | paso g _ ih =>
    obtain ⟨u,v⟩ := baja h g
    obtain ⟨j,k⟩ := ih u
    exact ⟨j,Nat.le_trans k v⟩

theorem disminuye {n s t : Nat} (h : Llega s) (p : Fuente n s) (q : Hoja (18*n+13) t) :
    Llega t ∧ E t<E s := by
  obtain ⟨u,_,v⟩ := racha h (valor p).1
  have g := sigue u
  rw [show T (36*n+27-1)=18*n+13 by unfold T; split <;> omega] at g
  obtain ⟨w,y⟩ := cadena g q.1
  rw [v (by omega),par u (by omega) (by omega),show (36*n+27-1)/2=18*n+13 by omega]
  exact ⟨w,by omega⟩

#print axioms unica
#print axioms racha
#print axioms baja
#print axioms disminuye
end ParesTerminales
