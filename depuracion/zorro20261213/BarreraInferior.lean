/- Contar dos barreras inferiores de paridad en una progresión
   de paso impar, desde la primera entrada hasta la última. -/
import CotaExceso
namespace BarreraInferior
open Salidas TiempoTecho PalabrasExcursion
variable {l a b d r x : Nat} {B : Nat → Nat → Bool}

def arbol (B : Nat → Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, d, r => if B d r then 1 else 0
  | l+1, d, r => if B d r then
      arbol B l (d+1) r + arbol B l (d+1) (r+1) else 0

def camino (B : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat
  | 0, d, r, _ => if B d r then 1 else 0
  | l+1, d, r, x => if B d r then
      camino B l (d+1) (r+x%2) (T x) else 0

theorem criterio : camino B l d r x=1 ↔
    ∀ i, i≤l → B (d+i) (r+cuenta i x)=true := by
  induction l generalizing d r x with
  | zero => simp [camino,cuenta]
  | succ l ih =>
    rw [camino]
    by_cases p : B d r=true
    · rw [if_pos p,ih]
      constructor
      · intro g i u
        cases i with
        | zero => exact p
        | succ i =>
          rw [cuenta,show d+(i+1)=d+1+i by omega,
            show r+(cuenta i (T x)+x%2)=r+x%2+cuenta i (T x) by omega]
          exact g i (by omega)
      intro g i u
      have a := g (i+1) (by omega)
      rw [cuenta,show d+(i+1)=d+1+i by omega,
        show r+(cuenta i (T x)+x%2)=r+x%2+cuenta i (T x) by omega] at a
      exact a
    rw [if_neg p]
    exact ⟨fun v => by omega,fun g => False.elim (p (g 0 (by omega)))⟩

theorem binario (B : Nat → Nat → Bool) (l d r x : Nat) :
    camino B l d r x≤1 := by
  induction l generalizing d r x with
  | zero => rw [camino]; split <;> omega
  | succ l ih =>
    rw [camino]
    split
    · exact ih _ _ _
    omega

theorem total (B : Nat → Nat → Bool) (l d r a b : Nat) (g : b%2=1) :
    suma (fun i => camino B l d r (a+b*i)) (2^l)=arbol B l d r := by
  induction l generalizing d r a b with
  | zero => simp [suma,camino,arbol]
  | succ l ih =>
    by_cases e : B d r=true
    · have tramo (u : Nat) (h : u≤1) :
          suma (fun i => camino B (l+1) d r (a+b*(2*i+u))) (2^l)=
            arbol B l (d+1) (r+(a+b*u)%2) := by
        by_cases p : (a+b*u)%2=0
        · have y (i : Nat) : camino B (l+1) d r (a+b*(2*i+u)) =
              camino B l (d+1) (r+(a+b*u)%2) (T (a+b*u)+b*i) := by
            have v := ascenso (a:=a) (q:=b) (u:=i) h
            rw [camino,if_pos e,show (a+b*(2*i+u))%2=(a+b*u)%2 by omega,
              show T (a+b*(2*i+u))=T (a+b*u)+b*i by unfold T; split <;> omega]
          simp only [y]
          exact ih _ _ _ _ g
        have y (i : Nat) : camino B (l+1) d r (a+b*(2*i+u)) =
            camino B l (d+1) (r+(a+b*u)%2) (T (a+b*u)+3*b*i) := by
          have v := ascenso (a:=a) (q:=b) (u:=i) h
          rw [camino,if_pos e,show (a+b*(2*i+u))%2=(a+b*u)%2 by omega,
            show T (a+b*(2*i+u))=T (a+b*u)+3*b*i by
              rw [Nat.mul_assoc]; unfold T; split <;> omega]
        simp only [y]
        exact ih _ _ _ _ (by omega)
      have p := tramo 0 (by decide)
      simp only [Nat.add_zero,Nat.mul_zero] at p
      rw [Nat.pow_succ',MasaParidades.separar,p,tramo 1 (by decide),arbol,if_pos e]
      by_cases h : a%2=0
      · rw [h,show (a+b*1)%2=1 by omega,Nat.add_zero r]
      rw [show a%2=1 by omega,show (a+b*1)%2=0 by omega,Nat.add_zero r,Nat.add_comm]
    simp only [camino,arbol,if_neg e,SumaParidades.constante,Nat.mul_zero]

theorem extraer (f : Nat → Nat) (n : Nat) (g : ∀ i, f i≤1) :
    Muchos (suma f n) (fun i => i<n ∧ f i=1) := by
  induction n with
  | zero => exact ninguno _
  | succ n ih =>
    rw [suma]
    by_cases a : f n=0
    · rw [a,Nat.add_zero]
      exact imagen (f:=id) ih (fun _ b => ⟨Nat.lt_succ_of_lt b.1,b.2⟩) (fun _ _ _ _ e => e)
    have b : f n=1 := by have := g n; omega
    rw [b]
    have t : Muchos 1 (fun i => i=n) :=
      ⟨fun _ => n,fun _ _ => rfl,fun _ _ a c _ => by omega⟩
    have v := unir ih t (by rintro i ⟨u,_⟩ e; omega)
    apply imagen (f:=id) v _ (fun _ _ _ _ e => e)
    rintro i (⟨u,p⟩|rfl)
    · exact ⟨Nat.lt_succ_of_lt u,p⟩
    exact ⟨Nat.lt_succ_self _,b⟩

def estricta (d r : Nat) := decide (2^d≤3^r)
def holgada (d r : Nat) := decide (2^d<2*3^r)

end BarreraInferior
#print axioms BarreraInferior.criterio
#print axioms BarreraInferior.total
#print axioms BarreraInferior.extraer
