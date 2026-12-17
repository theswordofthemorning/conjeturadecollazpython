/- Cada nodo tiene fecha absoluta d y r entradas impares observadas.
   Una rama se elimina en cuanto 3^r ≥ 2^(d+1). -/
import LongitudBinomial
namespace ArbolPrefijos
open Salidas TiempoTecho PalabrasExcursion LongitudBinomial
variable {l t q a b d r x : Nat}

def arbol (q t : Nat) : Nat → Nat → Nat → Nat
  | 0, d, r => if 3^r<2^(d+1) then cargo q (r+t) else 0
  | l+1, d, r => if 3^r<2^(d+1) then
      arbol q t l (d+1) r + arbol q t l (d+1) (r+1) else 0

def camino (q t : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, d, r, _ => if 3^r<2^(d+1) then cargo q (r+t) else 0
  | l+1, d, r, x => if 3^r<2^(d+1) then
      camino q t l (d+1) (r+x%2) (T x) else 0

theorem aceptado (g : ∀ i, i≤l → 3^(r+cuenta i x)<2^(d+i+1)) :
    camino q t l d r x=cargo q (r+cuenta l x+t) := by
  induction l generalizing d r x with
  | zero =>
    have y := g 0 (by omega)
    rw [cuenta, Nat.add_zero,Nat.add_zero d] at y
    rw [camino,if_pos y,cuenta,Nat.add_zero]
  | succ l ih =>
    have y := g 0 (by omega)
    rw [cuenta,Nat.add_zero,Nat.add_zero d] at y
    rw [camino,if_pos y,cuenta,show r+(cuenta l (T x)+x%2)=r+x%2+cuenta l (T x) by omega]
    apply ih
    intro i e
    have z := g (i+1) (by omega)
    rw [cuenta,show r+(cuenta i (T x)+x%2)=r+x%2+cuenta i (T x) by omega,
      show d+(i+1)+1=d+1+i+1 by omega] at z
    exact z

theorem total (l d r q t a b : Nat) (g : b%2=1) :
    suma (fun i => camino q t l d r (a+b*i)) (2^l)=arbol q t l d r := by
  induction l generalizing d r a b with
  | zero => simp [suma,camino,arbol]
  | succ l ih =>
    by_cases e : 3^r<2^(d+1)
    · have tramo (u : Nat) (h : u≤1) :
          suma (fun i => camino q t (l+1) d r (a+b*(2*i+u))) (2^l)=
            arbol q t l (d+1) (r+(a+b*u)%2) := by
        by_cases p : (a+b*u)%2=0
        · have y (i : Nat) : camino q t (l+1) d r (a+b*(2*i+u)) =
              camino q t l (d+1) (r+(a+b*u)%2) (T (a+b*u)+b*i) := by
            have v := ascenso (a:=a) (q:=b) (u:=i) h
            rw [camino,if_pos e,show (a+b*(2*i+u))%2=(a+b*u)%2 by omega,
              show T (a+b*(2*i+u))=T (a+b*u)+b*i by unfold T; split <;> omega]
          simp only [y]
          exact ih _ _ _ _ g
        have y (i : Nat) : camino q t (l+1) d r (a+b*(2*i+u)) =
            camino q t l (d+1) (r+(a+b*u)%2) (T (a+b*u)+3*b*i) := by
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

end ArbolPrefijos
#print axioms ArbolPrefijos.aceptado
#print axioms ArbolPrefijos.total
