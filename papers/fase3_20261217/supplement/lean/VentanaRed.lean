/- Primera pérdida de un terminal de la componente inicial.
   Una visita ordinaria con tiempo para el sufijo evitaría la pérdida. -/
import RedHuellas
namespace VentanaRed
open Salidas RaicesGrafo TerminalesHuella FechasTerminales RedHuellas

def Fuera (L H x n : Nat) := ¬Dentro L H x (iterar n x)
def SinVisita (L H a : Nat) :=
  ∀ l b j, l<L → Lado l b → j≤H → iterar j b≠a

theorem corte {L H k x n : Nat} (u : k<L) (p : Lado k x) (r : Fuera L H x n) :
    ∃ i, H≤i ∧ i<n ∧ Dentro L H x (iterar i x) ∧ Fuera L H x (i+1) ∧
    Nueva (iterar i x) ∧ SinVisita L H (iterar (i+1) x) := by
  obtain ⟨m,a,b,c⟩ := minimo (P:=Fuera L H x) r
  have t : H<m := Nat.lt_of_not_ge (fun v => b (inicio u p v))
  cases m with
  | zero => omega
  | succ i =>
    have d : Dentro L H x (iterar i x) := Classical.byContradiction (c i (by omega))
    refine ⟨i,by omega,by omega,d,b,?_⟩
    unfold Fuera at b
    rw [sumar i 1] at b ⊢
    change ¬Dentro L H x (T (iterar i x)) at b
    have g : 0<iterar i x := positivo (positivoLado p) _
    have f : Nueva (iterar i x) := by
      apply Classical.byContradiction
      intro h
      exact b fun s v => d s (Classical.byContradiction (fun w => h ⟨s,v,w⟩))
    have w := FechasTerminales.ocho g f
    exact ⟨f,fun _ _ _ j l m e => b (avanzar d g (by omega) j l m e)⟩

theorem barrera {L H a : Nat} (h : 9≤H) (r : a%3≠0) (w : Nueva a)
    (f : SinVisita L H (T a)) :
    (a%3=1 ∧ 9*L+2≤T a) ∨ (a%3=2 ∧ 9*L+2≤4*a) := by
  have q := FechasTerminales.ocho (by omega) w
  have e : 2*T a = 3*a+1 := by unfold T; split <;> omega
  by_cases c : a%3=1
  · have p : T a%9=2 := by omega
    refine Or.inl ⟨c,Nat.le_of_not_gt ?_⟩
    intro t
    exact f (T a/9) (T a) 0 (by omega) (Or.inl (by omega)) (by omega) rfl
  have o : T a%9=8 := by omega
  obtain ⟨b,j,t,v,d,s⟩ := NueveOrigenes.ocho 5 o
  have m : 9*L+2≤b := Nat.le_of_not_gt
    (fun g => f (b/9) b j (by omega) (Or.inl (by omega)) (by omega) d)
  exact Or.inr ⟨by omega,by omega⟩

theorem intervalo {L H k x n : Nat} (p : Lado k x) (s : SinVisita L H (iterar n x))
    {d : Nat} (t : d≤n) (v : d+9≤H) : 9*L+2≤8*iterar (n-d) x := by
  obtain ⟨b,j,r,u,e,w⟩ := NueveOrigenes.nueve (libre p (n-d))
  refine Nat.le_of_not_gt ?_
  intro g
  apply s (b/9) b (j+d) (by omega) (Or.inl (by omega)) (by omega)
  rw [sumar j d,e,← sumar,Nat.sub_add_cancel t]

theorem necesaria {k L x H n : Nat} (p : Lado k x) (u : k<L) (h : 9≤H)
    (s : ¬BajaIndice k L H x) (t : 2*iterar n x+1<9*k+2) :
    ∃ i, H≤i ∧ i<n ∧ Nueva (iterar i x) ∧
    ((iterar i x%3=1 ∧ 9*L+2≤iterar (i+1) x) ∨
      (iterar i x%3=2 ∧ 9*L+2≤4*iterar i x)) ∧
    (∀ d, d+9≤H → 9*L+2≤8*iterar (i+1-d) x) := by
  have f : Fuera L H x n := fun c => s (pequeno u c (libre p n) t)
  obtain ⟨i,g,a,_,_,b,c⟩ := corte u p f
  refine ⟨i,g,a,b,?_,fun d j => intervalo p c (by omega : d≤i+1) j⟩
  rw [sumar i 1] at c ⊢
  exact barrera h (libre p i) b c

#print axioms corte
#print axioms barrera
#print axioms intervalo
#print axioms necesaria
end VentanaRed
