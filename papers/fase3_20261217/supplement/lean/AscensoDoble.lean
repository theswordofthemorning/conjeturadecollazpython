/- Cuatro entradas impares, un centro con ambas barreras,
   doce impares, 01 y una palabra final de peso dado. -/
import DobleBalota
namespace AscensoDoble
open Salidas PalabrasExcursion ProductoPalabras DosLadosDensos DobleBalota
open BinomioExcursion
variable {n w k l x : Nat}

def Inicio (n w x : Nat) := cuenta 4 x=4 ∧ Ambos n w x

def Forma (n w k l x : Nat) :=
  Inicio n w x ∧ cuenta 12 (iterar n x)=12 ∧
  iterar (n+12) x%2=0 ∧ T (iterar (n+12) x)%2=1 ∧
  cuenta k (iterar (n+12+2) x)=l

theorem todos (n : Nat) : Bloque n 1 (fun x => cuenta n x=n) := by
  have p : elegir n n=1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [elegir,ih,fuera (by omega : n<n+1)]
  simpa only [p] using peso n n

theorem inicio (n w : Nat) : Bloque (4+n) (comunes n w) (Inicio (4+n) (4+w)) := by
  have u : Bloque (4+n) (1*comunes n w) (Inicio (4+n) (4+w)) := by
    apply producto (todos 4) _ (bloque n w)
    · exact fun _ p q => ⟨p,pegar (lleno p) q⟩
    intro x t e
    exact (TrasladoSufijo.trasladar x 4 t).1.trans e
  rwa [Nat.one_mul] at u

theorem final (k l : Nat) :
    Bloque (2+k) (elegir k l)
      (fun y => y%2=0 ∧ T y%2=1 ∧ cuenta k (iterar 2 y)=l) := by
  have s : Bloque (1+k) (1*elegir k l)
      (fun y => y%2=1 ∧ cuenta k (T y)=l) :=
    producto (letra (by decide : 1≤1)) (fija _) (peso k l) (fun _ p q => ⟨p,q⟩)
  have b := producto (R:=fun y => y%2=0 ∧ T y%2=1 ∧ cuenta k (iterar 2 y)=l)
    (letra (by decide : 0≤1)) (fija _) s (fun _ p q => ⟨p,q⟩)
  simpa only [← Nat.add_assoc,Nat.one_mul] using b

theorem despues (k l : Nat) :
    Bloque (12+(2+k)) (elegir k l)
      (fun y => cuenta 12 y=12 ∧ iterar 12 y%2=0 ∧ T (iterar 12 y)%2=1 ∧
        cuenta k (iterar 2 (iterar 12 y))=l) := by
  have e : Estable 12 (fun x => cuenta 12 x=12) :=
    fun x t h => (TrasladoSufijo.trasladar x 12 t).1.trans h
  have b := producto (R:=fun y => cuenta 12 y=12 ∧ iterar 12 y%2=0 ∧
    T (iterar 12 y)%2=1 ∧ cuenta k (iterar 2 (iterar 12 y))=l)
    (todos 12) e (final k l) (fun _ p q => ⟨p,q⟩)
  simpa only [Nat.one_mul] using b

theorem familia (n w k l : Nat) :
    Bloque (4+n+(12+(2+k))) (comunes n w*elegir k l) (Forma (4+n) (4+w) k l) := by
  have e : Estable (4+n) (Inicio (4+n) (4+w)) := by
    intro x t h
    exact ⟨(TrasladoSufijo.previo x (4+n) t 4 (by omega)).trans h.1,
      DosLadosDensos.estable _ _ _ _ h.2⟩
  apply producto (inicio n w) e (despues k l)
  intro x p q
  unfold Forma
  rw [sumar (4+n+12) 2,sumar (4+n) 12]
  exact ⟨p,q⟩

theorem impares (u : cuenta n x=n) {i : Nat} (v : i<n) : iterar i x%2=1 := by
  have t := entre (by omega : i+1≤n) u
  rw [BalanceImpares.anadir] at t
  have := RelojMinimos.peso i x
  omega

theorem racha (u : cuenta n x=n) : 2^n*(iterar n x+1)=3^n*(x+1) := by
  induction n with
  | zero => simp [iterar]
  | succ n ih =>
    have t := impares u (Nat.lt_succ_self n)
    have b : 2*(T (iterar n x)+1)=3*(iterar n x+1) := by unfold T; split <;> omega
    rw [BalanceImpares.anadir] at u
    rw [Nat.pow_succ,Nat.pow_succ',sumar n 1,Nat.mul_assoc]
    change 2^n*(2*(T (iterar n x)+1))=_
    rw [b,Nat.mul_left_comm _ 3,ih (by omega),Nat.mul_assoc]

end AscensoDoble
#print axioms AscensoDoble.inicio
#print axioms AscensoDoble.familia
#print axioms AscensoDoble.impares
#print axioms AscensoDoble.racha
