/- En el plazo 6h/5, de las siete clases de la primera criba sólo
   pueden faltar contactos en tres clases y un índice individual. -/
import RachaVisitante
namespace TresClasesIzquierda
open Salidas RaicesGrafo CribaIzquierda RachaVisitante

def Tres (k : Nat) := k%64=21 ∨ k%512=303 ∨ k%64=63

theorem primera {k h H : Nat} (e : k%2048=682) (w : k<2^(h+1))
    (g : h+4≤H) : Contacto H k (9*k+2) := by
  have r := trasladado 2 2 (k/4)
  rw [show 2+2^2*(k/4)=k by omega,show termino 2 2=5 by decide,
    show pendiente 2 2=9 by decide] at r
  obtain ⟨n,s,d,f⟩ := factor (a:=(3*k+2)/4) (by omega)
  have b := cota (h:=h) (n:=n) (s:=s) (by omega) f
  have p : 0<n := by
    cases n with
    | zero => simp at d; omega
    | succ n => omega
  exact corto (n:=n) (u:=3*s) r (by omega) (by omega)
    (by rw [Nat.mul_left_comm]; omega) (by omega) p (by decide) (by omega)

set_option maxHeartbeats 4000000 in
theorem tabla :
    ∀ h ∈ List.range 35, 20≤h → ∀ n ∈ List.range 35, n≤h → 6*h/5<n+7 →
    ∀ s ∈ List.range 8, s%2=1 → 2^n*s<2^(h+1) → 2^(n+5)*s%27=19 →
    (n=20 ∧ s=5) ∨ (n=25 ∧ s=1) := by decide +kernel

theorem borde {k h n s : Nat} (a : 20≤h) (t : 2^n*s<2^(h+1))
    (u : 27*k+19=2^n*s*32) (f : s%2=1) (l : 6*h/5<n+7) :
    k=6213783 ∨ k=39768215 := by
  have b := cota t f
  have m : s<8 := by
    apply Nat.lt_of_not_ge
    intro e
    have v := Nat.mul_le_mul_left (2^n) e
    have r := Nat.pow_le_pow_right (by decide : 0<2) (show h+1≤n+3 by omega)
    rw [show 2^(n+3)=2^n*2^3 by rw [Nat.pow_add],show 2^3=8 by decide] at r
    omega
  have v : 2^(n+5)*s%27=19 := by
    rw [Nat.pow_add,Nat.mul_right_comm,show 2^5=32 by decide]
    omega
  rcases tabla h (List.mem_range.mpr (by omega)) a n (List.mem_range.mpr (by omega))
      b l s (List.mem_range.mpr m) f t v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem segunda {k h H : Nat} (e : k%16384=4247) (w : k<2^(h+1))
    (a : 20≤h) (g : 6*h/5≤H) :
    Contacto H k (9*k+2) ∨ (k=39768215 ∧ H<32) := by
  have r := trasladado 5 23 (k/32)
  rw [show 23+2^5*(k/32)=k by omega,show termino 5 23=59 by decide,
    show pendiente 5 23=81 by decide] at r
  obtain ⟨n,s,d,f⟩ := factor (a:=(27*k+19)/32) (by omega)
  have p : 0<n := by
    cases n with
    | zero => simp at d; omega
    | succ n => omega
  by_cases b : n+7≤H
  · exact Or.inl (corto (n:=n) (u:=3*s) r (by omega) (by omega)
      (by rw [Nat.mul_left_comm]; omega) (by omega) p (by decide) (by omega))
  rcases borde (k:=k) (n:=n) (s:=s) a (by omega) (by omega) f (by omega) with u|u
  · subst k
    exact Or.inl ⟨2182069,176747609,0,8,by decide,Or.inr rfl,by omega,by omega,by decide⟩
  by_cases l : H<32
  · exact Or.inr ⟨u,l⟩
  subst k
  exact Or.inl ⟨5592405,50331647,32,26,by decide,Or.inl rfl,by omega,by omega,by decide⟩

theorem tres {k h H : Nat} (p : 0<k) (w : k<2^(h+1)) (a : 20≤h)
    (g : 6*h/5≤H) (f : ¬Contacto H k (9*k+2)) :
    Tres k ∨ (k=39768215 ∧ H<32) := by
  rcases sinContacto p (by omega) f with (r|r|r|r|r|r)|r
  · exact Or.inl (Or.inl r)
  · exact Or.inl (Or.inr (Or.inl r))
  · exact False.elim (f (primera r w (by omega)))
  · exact Or.inr ((segunda r w a g).resolve_left f)
  · exact False.elim (f (catorce (by omega) (by omega)))
  · exact False.elim (f (cincuenta (by omega) (by omega)))
  exact Or.inl (Or.inr (Or.inr r))

theorem dosMas {k h H : Nat} (p : 0<k) (w : k<2^(h+1)) (a : 20≤h)
    (g : 6*h/5+2≤H) (f : ¬Contacto H k (9*k+2)) : Tres k := by
  rcases tres p w a (by omega) f with r|⟨rfl,m⟩
  · exact r
  have v : h<25 := by omega
  have u := Nat.pow_le_pow_right (by decide : 0<2) (show h+1≤25 by omega)
  omega

#print axioms primera
#print axioms tabla
#print axioms borde
#print axioms segunda
#print axioms tres
#print axioms dosMas
end TresClasesIzquierda
