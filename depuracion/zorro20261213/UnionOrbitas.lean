/- Cantidad de valores distintos alcanzados desde los Y primeros
   positivos antes de la primera salida del intervalo. -/
import UnirTramos
namespace UnionOrbitas
open Salidas TiempoTecho UnirTramos TramosDisjuntos
variable {f : Nat → Nat} {k h q Y x j : Nat}

def Contiene (f : Nat → Nat) (k Y : Nat) :=
  ∀ x, 0<x → x≤Y → En f k x

theorem construir (p : Y<2^h) (s : 3^q≤2^h) :
    ∃ f k, Lista (2^h) f k ∧ Contiene f k Y ∧
      k≤suma (fun i => CapasPrefijos.coste h q (f i)) k+Y*borde h := by
  induction Y with
  | zero =>
    refine ⟨fun _ => 0,0,⟨fun i t => by omega,fun i j _ t => by omega,?_⟩,
      fun x g t => by omega,by omega⟩
    rintro y ⟨i,t,_⟩
    omega
  | succ Y ih =>
    obtain ⟨f,k,l,a,b⟩ := ih (by omega)
    obtain ⟨n,t,u⟩ := primero (2^h) f k (Y+1)
    refine ⟨pegar f k (Y+1),k+n,extender l t u,?_,?_⟩
    · intro x v w
      by_cases e : x=Y+1
      · subst x
        exact incluye (i:=0) t (Nat.zero_le _) p
      exact anterior (a x v (by omega)) n _
    have d := tramo (x:=Y+1) (Nat.succ_pos Y) p (n:=n) (fun i r => (u i r).1)
      (fun i j r w => (u j w).2.2 i r) s
    rw [UnirTramos.coste,Nat.succ_mul]
    omega

theorem incluir (l : Lista (2^h) f k) (a : Contiene f k Y)
    (g : 0<x) (b : x≤Y) (t : ∀ i, i≤j → iterar i x<2^h) :
    En f k (iterar j x) := by
  induction j with
  | zero => exact a x g b
  | succ j ih =>
    have e := t (j+1) (Nat.le_refl _)
    rw [sumar j 1] at e ⊢
    exact l.sigue _ (ih fun i v => t i (by omega)) e

theorem cota (p : Y<2^h) (s : 3^q≤2^h) :
    ∃ f k, Lista (2^h) f k ∧ Contiene f k Y ∧ k≤CapasPrefijos.bosque q h 0+Y*borde h := by
  obtain ⟨f,k,l,a,b⟩ := construir p s
  have v := SumaParidades.inyectiva (CapasPrefijos.coste h q) l.acotada l.unica
  have w := CapasPrefijos.todas (q:=q) (h:=h) (l:=h) (t:=0) rfl
  exact ⟨f,k,l,a,Nat.le_trans b (Nat.add_le_add_right (Nat.le_trans v w) _)⟩

end UnionOrbitas
#print axioms UnionOrbitas.construir
#print axioms UnionOrbitas.incluir
#print axioms UnionOrbitas.cota
