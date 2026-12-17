/- Intersección de la barrera desde la izquierda y la derecha. -/
import BalotaDensa
namespace DobleBalota
open TiempoTecho PalabrasExcursion BinomioExcursion SumaBinomial SumaParidades
open ProductoPalabras LadoDenso DosLadosDensos CuentaDensa
variable {a b n k w : Nat}

theorem puntual (n w : Nat) :
    total n (fun j => if j=w then 1 else 0)=elegir n w := by
  have t (l : Nat) :
      suma (fun j => elegir n j*(if j=w then 1 else 0)) l =
      if w<l then elegir n w else 0 := by
    induction l with
    | zero => simp [suma]
    | succ l ih =>
      rw [suma,ih]
      by_cases g : l=w
      · subst l; simp
      rw [if_neg g,Nat.mul_zero,Nat.add_zero]
      split <;> split <;> omega
  unfold total
  rw [t]
  split
  · rfl
  exact (fuera (by omega : n<w)).symm

theorem maximo (g : b%2=1) (p : Muchos k (Clase a b n w)) : k≤elegir n w := by
  obtain ⟨f,d,s⟩ := p
  let F := fun j => if j=w then 1 else 0
  have r := inyectiva (fun i => F (cuenta n (a+b*i))) (g:=f) (l:=k) (n:=2^n)
    (fun i t => (d i t).1) (fun i j t u e => by have := s i j (by omega) u e; omega)
  rw [periodo n F g,puntual] at r
  have t := inferior (fun i => F (cuenta n (a+b*f i))) 1 (l:=k) (fun i q => by
    unfold F; rw [if_pos (d i q).2]; exact Nat.le_refl _)
  rw [Nat.mul_one] at t
  exact Nat.le_trans t r

def comunes (n w : Nat) := 2*buenas n w-elegir n w

theorem cantidad (g : 32*n≤39*w+7) : elegir n w≤8*comunes n w := by
  have := BalotaDensa.octavo g
  unfold comunes
  omega

theorem bloque (n w : Nat) : Bloque n (comunes n w) (Ambos n w) := by
  intro a b g
  by_cases chico : 2*buenas n w≤elegir n w
  · rw [show comunes n w=0 by unfold comunes; omega]; exact ninguno _
  let P (i : Nat) := i<2^n ∧ Lado false n w (a+b*i)
  let Q (i : Nat) := Lado true n w (a+b*i)
  have u : Muchos (buenas n w) P := realizar false n w a b g
  have v : Muchos (buenas n w) (fun i => i<2^n ∧ Q i) := realizar true n w a b g
  have t : buenas n w≤elegir n w := by
    apply maximo (a:=a) g
    exact imagen (f:=id) u (fun _ h => ⟨h.1,h.2.1⟩) (fun _ _ _ _ e => e)
  let r := elegir n w-buenas n w
  have y : ¬Muchos (r+1) (fun i => P i ∧ ¬Q i) := by
    intro d
    have z := unir d v (fun _ p q => p.2 q.2)
    have m : Muchos (r+1+buenas n w) (Clase a b n w) := by
      refine imagen (f:=id) z ?_ (fun _ _ _ _ e => e)
      rintro i (h|h)
      · exact ⟨h.1.1,h.1.2.1⟩
      exact ⟨h.1,h.2.1⟩
    have := maximo g m
    unfold r at this
    omega
  have e : comunes n w+r≤buenas n w := by unfold comunes r; omega
  have c := SeleccionMarcas.excluir (RetornoExcursion.recortar u e) y
  exact imagen (f:=id) c (fun _ h => ⟨h.1.1,h.1.2,h.2⟩) (fun _ _ _ _ x => x)

end DobleBalota
#print axioms DobleBalota.maximo
#print axioms DobleBalota.cantidad
#print axioms DobleBalota.bloque
