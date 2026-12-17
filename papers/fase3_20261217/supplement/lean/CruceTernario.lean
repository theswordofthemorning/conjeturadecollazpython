/- Umbral de ganancia a/b y longitudes entre l y h inclusive.
   La intersección se descuenta en el mismo residuo. -/
import ConteoTernario
namespace CruceTernario
open TiempoTecho ConteoTernario
variable {h l a b y : Nat}

def admite : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, l, a, b, _ => if l=0 ∧ a<b then 1 else 0
  | h+1, l, a, b, y => if l=0 ∧ a<b then 1 else
      min 1 (admite h (l-1) (2*a) b (2*y)+rama (admite h (l-1) (2*a) (3*b)) y)

def hijos (h l a b y : Nat) :=
  admite h (l-1) (2*a) b (2*y)+rama (admite h (l-1) (2*a) (3*b)) y

def ambos (h l a b y : Nat) := hijos h l a b y-1

def soloVacia (h l a b y : Nat) :=
  if l=0 ∧ a<b ∧ hijos h l a b y=0 then 1 else 0

def cantidad (h l a b : Nat) := suma (admite h l a b) (3^h)

theorem binaria (h l a b y : Nat) : admite h l a b y≤1 := by
  cases h <;> rw [admite] <;> split <;> omega

theorem periodo (h l a b : Nat) : Periodica (admite h l a b) (3^h) := by
  induction h generalizing l a b with
  | zero => intro i; rw [admite,admite]
  | succ h ih =>
    intro i
    have pe := ih (l-1) (2*a) b
    have po := ih (l-1) (2*a) (3*b)
    have q := Nat.pow_pos (n:=h) (by decide : 0<3)
    rw [admite,admite,Nat.pow_succ']
    by_cases g : l=0 ∧ a<b
    · rw [if_pos g,if_pos g]
    rw [if_neg g,if_neg g]
    have c : admite h (l-1) (2*a) b (2*(3*3^h+i))=admite h (l-1) (2*a) b (2*i) := by
      rw [show 2*(3*3^h+i)=3^h+(3^h+(3^h+(3^h+(3^h+(3^h+2*i))))) by omega]
      repeat' rw [pe _]
    rw [c]
    unfold rama
    rw [show (3*3^h+i)%3=i%3 by omega]
    by_cases r : i%3=2
    · rw [if_pos r,if_pos r,show (2*(3*3^h+i)-1)/3=3^h+(3^h+(2*i-1)/3) by omega,
        po _,po _]
    rw [if_neg r,if_neg r]

theorem balance (h l a b y : Nat) :
    admite (h+1) l a b y+ambos h l a b y=hijos h l a b y+soloVacia h l a b y := by
  rw [admite]
  change (if l=0 ∧ a<b then 1 else min 1 (hijos h l a b y))+_ = _
  unfold ambos soloVacia
  split <;> split <;> omega

theorem recurrencia (h l a b : Nat) :
    cantidad (h+1) l a b+suma (ambos h l a b) (3^(h+1)) =
      3*cantidad h (l-1) (2*a) b+cantidad h (l-1) (2*a) (3*b)+
      suma (soloVacia h l a b) (3^(h+1)) := by
  unfold cantidad
  rw [← SumaParidades.adicion]
  simp only [balance]
  rw [SumaParidades.adicion,Nat.pow_succ']
  have t : suma (hijos h l a b) (3*3^h)=_ :=
    ramas _ _ (periodo h (l-1) (2*a) b) (periodo h (l-1) (2*a) (3*b)) (SufijoDiadico.impar h)
  rw [t]

end CruceTernario
#print axioms CruceTernario.binaria
#print axioms CruceTernario.periodo
#print axioms CruceTernario.balance
#print axioms CruceTernario.recurrencia
