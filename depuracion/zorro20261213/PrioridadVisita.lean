/- Elegir R siempre que esté disponible. En su ausencia cualquier
   bajada conserva el primer índice, con el coste de su propia letra. -/
import PrimeraVertical
namespace VisitaFuente
open Salidas VecinasPrefijo TerminalesHuella InversaHuellas FuenteTerminal
variable {a b c x s n m i j d r u v : Nat}

inductive Regla : Nat → Nat → Nat → Nat → Prop where
  | R {a b : Nat} : a%3=2 → 3*b+1=2*a → Regla a b 0 1
  | P {a b : Nat} : a%3≠2 → a%2=0 → b=a/2 → Regla a b 1 0
  | D {a b : Nat} : a%3≠2 → a>1 → a%4=1 → 4*b=3*a+1 → Regla a b 2 0
  | V {a b : Nat} : a%3≠2 → a>1 → a%2=1 → b=a/2 →
      (∃ F, FinImpar a F ∧ F%4=1) → Regla a b 1 0

theorem baja (p : Regla a b d r) : Baja a b := by
  cases p with
  | R g h => exact .inr (.inr (.inl ⟨g,h⟩))
  | P _ g h => exact .inl ⟨g,h⟩
  | D _ g h q => exact .inr (.inl ⟨g,h,q⟩)
  | V _ g h q w => exact .inr (.inr (.inr ⟨g,h,q,w⟩))

theorem libre (g : a%3≠2) : Libre a := by
  intro m p
  unfold Previa at p
  omega

theorem ajuste (p : Regla a b d r) :
    Primera a n i ↔ ∃ j, Primera b n j ∧ i+r=j+d := by
  cases p with
  | R g h =>
    have y : T b=a := Salidas.paso _ (by omega)
    have q := impar (x:=b) (i:=i) (n:=n) (by omega)
    rw [y] at q
    refine ⟨fun u => ⟨i+1,q.mpr u,by omega⟩,?_⟩
    rintro ⟨j,u,e⟩
    rw [show j=i+1 by omega] at u
    exact q.mp u
  | P h g u =>
    have y : T a=b := Salidas.paso _ (by omega)
    cases i with
    | zero =>
      exact ⟨fun p => False.elim (libre h _ p.1),fun ⟨_,_,e⟩ => by omega⟩
    | succ i =>
      rw [adelanta,and_iff_right (libre h),y]
      exact ⟨fun p => ⟨i,p,by omega⟩,fun ⟨j,p,e⟩ => by rwa [show i=j by omega]⟩
  | D h g u w =>
    have y : T a=2*b := Salidas.paso _ (by omega)
    have z : T (2*b)=b := Salidas.paso _ (by omega)
    have t : Libre (2*b) := by
      intro m p
      unfold Previa at p
      omega
    match i with
    | 0 => exact ⟨fun p => False.elim (libre h _ p.1),fun ⟨_,_,e⟩ => by omega⟩
    | 1 =>
      rw [adelanta,y,cero]
      exact ⟨fun p => False.elim (t _ p.2),fun ⟨_,_,e⟩ => by omega⟩
    | i+2 =>
      rw [adelanta,and_iff_right (libre h),y,adelanta,and_iff_right t,z]
      exact ⟨fun p => ⟨i,p,by omega⟩,fun ⟨j,p,e⟩ => by rwa [show i=j by omega]⟩
  | V h g u w f =>
    cases i with
    | zero => exact ⟨fun p => False.elim (libre h _ p.1),fun ⟨_,_,e⟩ => by omega⟩
    | succ i =>
      have e : a=2*b+1 := by omega
      subst a
      obtain ⟨F,l,t⟩ := mitad.mp f
      rw [verticalExacta l t]
      exact ⟨fun p => ⟨i,p,by omega⟩,fun ⟨j,p,e⟩ => by rwa [show i=j by omega]⟩

inductive Hasta : Nat → Nat → Nat → Nat → Prop where
  | fin {s : Nat} : Terminal s → Hasta s s 0 0
  | paso {x a s d r u v : Nat} : Regla x a d r → Hasta a s u v → Hasta x s (d+u) (r+v)

theorem existe (g : 0<x) : ∃ s d r, Hasta x s d r := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases p : Terminal x
    · exact ⟨x,0,0,.fin p⟩
    have h : ∃ b d r, Regla x b d r := by
      by_cases u : x%3=2
      · exact ⟨(2*x-1)/3,0,1,.R u (by omega)⟩
      obtain ⟨b,w⟩ := Classical.byContradiction (fun c : ¬∃ b, Baja x b =>
        p fun b t => c ⟨b,t⟩)
      rcases w with ⟨e,f⟩|⟨e,f,q⟩|⟨e,_⟩|⟨e,f,q,t⟩
      · exact ⟨b,_,_,.P u e f⟩
      · exact ⟨b,_,_,.D u e f q⟩
      · omega
      exact ⟨b,_,_,.V u e f q t⟩
    obtain ⟨a,d,r,o⟩ := h
    obtain ⟨t,l,_⟩ := menor g (baja o)
    obtain ⟨s,_,_,q⟩ := ih a l t
    exact ⟨s,_,_,.paso o q⟩

theorem regresa (p : Hasta x s d r) (q : Primera s n j) :
    ∃ i, Primera x n i ∧ i+r=j+d := by
  induction p with
  | fin => exact ⟨_,q,rfl⟩
  | @paso x a s d r u v w _ ih =>
    obtain ⟨k,h,l⟩ := ih q
    have g : r≤k+d := by
      cases w with
      | R m t =>
        cases k with
        | zero => exact False.elim (imparLibre (by omega : a%2=1) _ h.1)
        | succ => omega
      | _ => omega
    exact ⟨k+d-r,(ajuste w).mpr ⟨k,h,by omega⟩,by omega⟩

theorem cuenta (p : Hasta x s d r) :
    Primera x n i ↔ ∃ j, Primera s n j ∧ i+r=j+d := by
  induction p generalizing i with
  | fin =>
    exact ⟨fun w => ⟨_,w,rfl⟩,fun ⟨j,p,e⟩ => by rwa [show i=j by omega]⟩
  | @paso x a s d r u v w q ih =>
    rw [ajuste w]
    constructor
    · rintro ⟨j,t,e⟩
      obtain ⟨k,g,h⟩ := (ih (i:=j)).mp t
      exact ⟨k,g,by omega⟩
    rintro ⟨k,g,h⟩
    obtain ⟨j,t,e⟩ := regresa q g
    exact ⟨j,t,by omega⟩

end VisitaFuente
#print axioms VisitaFuente.existe
#print axioms VisitaFuente.ajuste
#print axioms VisitaFuente.cuenta
