/- La huella de un lado que sale queda determinada para todos los
   horizontes a la vez por tres fechas y el índice de salida. -/
import TresFechas
namespace SincroniaHuellas
open Salidas TerminalesHuella RedHuellas OrdenHuellas SalidaTerminal
open ComponenteTerminal TramoComun
variable {L H z x y n i j k h m t : Nat}

def Perfil (B : Nat → Prop) (x n i j k : Nat) := ∀ h t,
    Huella B x h t ↔ B t ∨ (i≤h ∧ Hoja (18*n+13) t) ∨
      (j≤h ∧ Hoja (27*n+20) t) ∨ ∃ l, k+l≤h ∧ Hoja (iterar l (27*n+20)) t

def Primera (L H x n m : Nat) :=
  Sale L H x (iterar m x) n ∧ ∀ i, i≤m → Dentro L H x (iterar i x)

theorem perfil (a : Miembro L H z x) (p : Primera L H x n m)
    {r : Nat} (q : Fechas (T (iterar m x)) (27*n+20) j k r) :
    Perfil (Red L H z) x n (m+1) (m+1+j) (m+1+k) := by
  have b : ∀ t, Hoja (T (iterar m x)) t → Red L H z t ∨ Hoja (18*n+13) t := by
    intro t g
    exact Or.imp_left (fun w => a.2.unir (p.1.1 _ w)) (((forma p.1.2.2).2 _).mp g)
  have e : iterar (m+1) x=T (iterar m x) := by rw [sumar m 1]; rfl
  have f : iterar (m+1+k) x=27*n+20 := by rw [sumar,e,q.comun]
  intro h t
  constructor
  · rintro (v|⟨l,u,w⟩)
    · exact .inl v
    by_cases c : l≤m
    · exact .inl (a.2.unir (p.2 l c _ w))
    by_cases d : m+1+k≤l
    · obtain ⟨o,rfl⟩ := Nat.exists_eq_add_of_le d
      rw [sumar,f] at w
      exact .inr (.inr (.inr ⟨o,u,w⟩))
    obtain ⟨o,rfl⟩ := Nat.exists_eq_add_of_le (show m+1≤l by omega)
    rw [sumar,e] at w
    have v : Hoja (T (iterar m x)) t ∨ (m+1+j≤h ∧ Hoja (27*n+20) t) := by
      by_cases l : o<j
      · exact .inl (q.antes _ l _ w)
      exact Or.imp_right (fun r => ⟨by omega,r⟩) (q.medio o (by omega) _ w)
    rcases v with v|v
    · exact (b _ v).elim Or.inl (fun r => .inr (.inl ⟨by omega,r⟩))
    exact .inr (.inr (.inl v))
  rintro (v|⟨u,w⟩|⟨u,w⟩|⟨l,u,w⟩)
  · exact .inl v
  · refine .inr ⟨_,u,?_⟩
    rw [e]
    exact ((forma p.1.2.2).2 _).mpr (.inr w)
  · refine .inr ⟨_,u,?_⟩
    rw [sumar,e]
    exact q.aporta _ w
  refine .inr ⟨_,u,?_⟩
  rw [sumar,f]
  exact w

theorem primera (a : Miembro L H z x) (w : Hoja (iterar i x) t)
    (b : ¬Red L H z t) : ∃ m n, Primera L H x n m := by
  have r : ¬Dentro L H x (iterar i x) := fun g => b (a.2.unir (g _ w))
  obtain ⟨m,_,g,v⟩ := RaicesGrafo.minimo (P:=fun k => ¬Dentro L H x (iterar k x)) r
  cases m with
  | zero =>
    obtain ⟨l,u,q⟩ := a.1
    exact False.elim (g (inicio u q (Nat.zero_le _)))
  | succ m =>
    have d : ∀ i, i≤m → Dentro L H x (iterar i x) :=
      fun i h => Classical.byContradiction (v i (by omega))
    rw [sumar m 1] at g
    change ¬Dentro L H x (T (iterar m x)) at g
    have f : FechasTerminales.Nueva (iterar m x) := by
      apply Classical.byContradiction
      intro h
      exact g (fun u j => d m (Nat.le_refl _) u (Classical.byContradiction fun o => h ⟨u,j,o⟩))
    obtain ⟨n,r⟩ := SalidaTerminal.existe (positivo (admitePos a.1) m) f
    exact ⟨m,n,⟨d _ (by omega),g,r⟩,d⟩

theorem comun (a : Miembro L H z x) (w : Hoja (iterar i x) t) (b : ¬Red L H z t) :
    ∃ n, ∀ y, Miembro L H z y → ∃ m d u, H≤m ∧ Clase n d u ∧
      Perfil (Red L H z) y n (m+1) (m+1+(3*d+(if u=0 then 3 else 1)))
        (m+1+(3*d+u+3)) ∧
      iterar (m+1+(3*d+u+3)) y=27*n+20 := by
  obtain ⟨m,n,p⟩ := primera a w b
  refine ⟨n,fun y l => ?_⟩
  have r := a.2.vuelta.unir l.2
  rcases ProlongacionTotal.iteraciones l.1 a.1 r.vuelta i t w with h|⟨j,h⟩
  · exact False.elim (b (l.2.unir h))
  obtain ⟨o,f,q⟩ := primera l (show Hoja (iterar j y) t from ⟨h,w.2⟩) b
  have eq := mismoIndice r p.1 q.1
  subst f
  have noTres : iterar o y%3 ≠ 0 := by
    obtain ⟨_,_,v⟩ := l.1
    exact libre v o
  obtain ⟨d,u,g,c⟩ := reloj q.1.2.2 noTres
  refine ⟨o,d,u,?_,g,perfil l q c,?_⟩
  · obtain ⟨k,y1,y2⟩ := l.1
    apply Nat.le_of_not_gt
    intro h
    have v := inicio y1 y2 (show o+1≤H by omega)
    rw [sumar o 1] at v
    exact q.1.2.1 v
  rw [sumar,sumar o 1]
  exact c.comun

end SincroniaHuellas
#print axioms SincroniaHuellas.perfil
#print axioms SincroniaHuellas.comun
