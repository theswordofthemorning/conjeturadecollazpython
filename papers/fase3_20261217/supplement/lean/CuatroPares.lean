/- Entrada por predecesor distinto en el tercer paso tras la racha. -/
import InduccionSalida
namespace CuatroPares
open Salidas RachaDerecha DosTrasRacha PredecesorSalida

def Nueva (k A s j : Nat) := Sitio k A ∧
    iterar j A=iterar (s+3) (81*k+20) ∧
    (0<j → iterar (j-1) A≠iterar (s+2) (81*k+20))

def Caso (F q : Nat) := (F%8=5 ∧ q=1) ∨ (F%8=7 ∧ q=3)

theorem salida {k s F : Nat} (e : Rama k s F) :
    iterar (s+3) (81*k+20)%3=2 →
    ∃ q, Caso F q ∧ 4*iterar (s+2) (81*k+20)+1=q*F ∧
    8*iterar (s+3) (81*k+20)=3*(q*F)+1 ∧ q*F%3=0 := by
  have z := (final e).2.2.2
  rw [show s+3=s+2+1 by omega,sumar (s+2) 1]
  change T (iterar (s+2) (81*k+20))%3=2 → _
  intro r
  change ∃ q, Caso F q ∧ 4*iterar (s+2) (81*k+20)+1=q*F ∧
    8*T (iterar (s+2) (81*k+20))=3*(q*F)+1 ∧ q*F%3=0
  rcases umbral e with ⟨a,b⟩|⟨a,b⟩
  · refine ⟨1,?_⟩
    unfold T Caso at *
    split at r <;> split <;> omega
  refine ⟨3,?_⟩
  unfold T Caso at *
  split at r <;> split <;> omega

theorem destino {k A s j : Nat} (p : Nueva k A s j) :
    iterar (s+3) (81*k+20)%3=2 := by
  obtain ⟨a,f,t⟩ := p
  cases j with
  | zero => rw [← f]; exact (sitio a).2
  | succ j =>
    have z : iterar j A≠iterar (s+2) (81*k+20) := t (by omega)
    rw [← f]
    rw [show s+3=s+2+1 by omega,sumar j 1,sumar (s+2) 1] at f
    rw [sumar j 1]
    change T (iterar j A)=T (iterar (s+2) (81*k+20)) at f
    change T (iterar j A)%3=2
    unfold T at f ⊢
    split at f <;> split at f <;> split <;> omega

theorem retroceso {k A j b G : Nat} (a : Sitio k A) (h : G%3=0)
    (b1 : 4*b+1=G) (f : 8*iterar j A=3*G+1)
    (p : 0<j → iterar (j-1) A≠b) :
    ∃ n, j=n+4 ∧ iterar n A=6*G+2 := by
  have r := sitio a
  cases j with
  | zero => change 8*A=3*G+1 at f; omega
  | succ j =>
    have u : iterar j A≠b := p (by omega)
    rw [sumar j 1] at f
    change 8*T (iterar j A)=3*G+1 at f
    have x : 4*iterar j A=3*G+1 := by unfold T at f; split at f <;> omega
    obtain ⟨m,rfl,w⟩ := obligado a (show iterar j A%3=1 by omega)
    have c : 2*iterar m A=3*G+1 := by omega
    cases m with
    | zero => change 2*A=3*G+1 at c; omega
    | succ m =>
      have t := distinto a m
      rw [sumar m 1] at c
      change 2*T (iterar m A)=3*G+1 at c
      have l : iterar m A=3*G+1 := by unfold T at c; split at c <;> omega
      obtain ⟨n,rfl,d⟩ := obligado a (show iterar m A%3=1 by omega)
      exact ⟨n,rfl,by omega⟩

theorem cuatro {k A s F j : Nat} (e : Rama k s F) (p : Nueva k A s j) :
    ∃ q n, Caso F q ∧ j=n+4 ∧ iterar n A=6*(q*F)+2 := by
  obtain ⟨q,w,b,f,h⟩ := salida e (destino p)
  rw [← p.2.1] at f
  obtain ⟨n,t,l⟩ := retroceso p.1 h b f p.2.2
  exact ⟨q,n,w,t,l⟩

#print axioms cuatro
end CuatroPares
