/- Mientras el parámetro sea múltiplo de ocho, tres pasos no
   incorporan ninguna hoja inferior a la de partida. -/
import PrimerCodigo
import HojasFuente
namespace BloquesCodigo
open Salidas TerminalesHuella VecinasPrefijo FechasTerminales IndiceTerminal
open InduccionImpares FuenteTerminal PrimerCodigo RelojFuente

def nodo (z : Nat) := 24*z-7
def grande (w z : Nat) := ∀ s, Fuente (z-1) s → 27*w≤s+14

variable {w z t s l k i : Nat}

theorem marca (q : Indice s l) (g : 27*w≤s+14) : w≤codigo l := by
  have := q.2.2
  unfold codigo
  split <;> omega

theorem fijo (p : Terminal s) (h : Hoja s t) : t=s := by
  obtain ⟨⟨_,b⟩,_⟩ := h
  cases b with
  | fin => rfl
  | paso v _ => exact False.elim (p _ v)

theorem alta (g : 0<t) : Terminal (144*t-5) := by
  have f : FinImpar (144*t-5) (9*(36*t-1)) := ⟨2,36*t-1,by omega,by omega,by omega⟩
  exact (clase (by omega)).mpr (Or.inr ⟨by omega,_,f,by omega⟩)

theorem tres (g : 0<t) : iterar 3 (nodo (8*t))=nodo (9*t) := by
  unfold nodo
  change T (T (T _))=_
  unfold T
  repeat' first | omega | split

theorem sigue (g : 0<t) (e : 27*w≤16*(8*t)+9) : grande w (9*t) := by
  intro s q
  unfold Fuente at q
  rw [show 16*(9*t-1)+11=144*t-5 by omega] at q
  rw [fijo (alta g) q]
  omega

theorem bloque (g : 0<t) (e : 27*w≤16*(8*t)+9) (q : grande w (8*t))
    (a : i<3) (h : Hoja (iterar i (nodo (8*t))) s) : 27*w≤s+14 := by
  have m : Hoja (144*t-5) s → 27*w≤s+14 := by
    intro f
    rw [fijo (alta g) f]
    omega
  have b : Hoja (nodo (8*t)) s → 27*w≤s+14 := by
    intro f
    rw [show nodo (8*t)=24*(8*t-1)+17 by unfold nodo; omega] at f
    rcases (SalidaTerminal.divide _ _).mp f with v|v
    · exact q _ v
    rw [show 18*(8*t-1)+13=144*t-5 by omega] at v
    exact m v
  have y : T (nodo (8*t))=2*(144*t-5) := by unfold nodo T; split <;> omega
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact b h
  · change Hoja (T (nodo (8*t))) s at h
    rw [y] at h
    have p : Baja (2*(144*t-5)) (144*t-5) := Or.inl ⟨by omega,by omega⟩
    obtain ⟨x,r,u⟩ := FechasTerminales.abrir p h
    have v : x=144*t-5 ∨ x=nodo (8*t) := by unfold Baja at r; unfold nodo; omega
    rcases v with rfl|rfl
    · exact m u
    exact b u
  change Hoja (T (T (nodo (8*t)))) s at h
  rw [y,show T (2*(144*t-5))=144*t-5 by unfold T; split <;> omega] at h
  exact m h

theorem recorrer (g : 0<t) (e : 27*w≤16*(8^k*t)+9) (q : grande w (8^k*t)) :
    iterar (3*k) (nodo (8^k*t))=nodo (9^k*t) ∧
    ∀ i s, i<3*k → Hoja (iterar i (nodo (8^k*t))) s → 27*w≤s+14 := by
  induction k generalizing t with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_zero]
    exact ⟨rfl,by intro i s h; omega⟩
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e q ⊢
    rw [Nat.pow_succ 9,Nat.mul_assoc (9^k),Nat.mul_succ,Nat.add_comm (3*k)]
    have p : 0<8^k*t := Nat.mul_pos (by exact Nat.pow_pos (by decide)) g
    have y := sigue p e
    rw [Nat.mul_left_comm 9 (8^k)] at y
    have j : 27*w≤16*(8^k*(9*t))+9 := by rw [Nat.mul_left_comm (8^k) 9]; omega
    obtain ⟨d,f⟩ := ih (by omega : 0<9*t) j y
    constructor
    · rw [sumar,tres p,Nat.mul_left_comm 9 (8^k)]
      exact d
    intro i s r h
    by_cases c : i<3
    · exact bloque p e q c h
    obtain ⟨a,u⟩ := Nat.exists_eq_add_of_le (by omega : 3≤i)
    rw [u,sumar,tres p,Nat.mul_left_comm 9 (8^k)] at h
    exact f a _ (by omega) h

end BloquesCodigo
#print axioms BloquesCodigo.alta
#print axioms BloquesCodigo.bloque
#print axioms BloquesCodigo.recorrer
