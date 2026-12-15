/- Retornos con m=768 y paso del coste por bloque al coste de una
   longitud cualquiera. Para pesos negativos se escala por 2^(|d| L). -/
import RepeticionLocal
namespace Franjas.Frecuencia
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 30000

def Cerca (j p : Nat) := 2^j ≤ 3^p ∧ 768*3^p < 769*2^j

theorem retorno {j p d a u b : Nat} (m : Cerca j p)
    (menos : 3^a < 2^d) (mas : 2^u < 3^b)
    (cociente : 768*3^b*2^d < 769*3^a*2^u) :
    Cerca (j+d) (p+a) ∨ Cerca (j+u) (p+b) := by
  by_cases h : 2^(j+d) ≤ 3^(p+a)
  · left
    refine ⟨h,?_⟩
    rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt m.2))
      (Nat.mul_lt_mul_of_pos_left menos (by have := Nat.two_pow_pos j; omega))
  right
  constructor
  · rw [Nat.pow_add 2 j,Nat.pow_add 3 p]
    exact Nat.le_trans (Nat.mul_le_mul_right _ m.1)
      (Nat.mul_le_mul_left _ (Nat.le_of_lt mas))
  rw [Nat.pow_add 3 p,Nat.pow_add 2 j]
  apply (Nat.mul_lt_mul_right (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _) : 0<3^a*2^d)).mp
  have l := Nat.mul_le_mul_left (768*3^b*2^d) (Nat.le_of_not_ge h)
  rw [Nat.pow_add 3 p,Nat.pow_add 2 j] at l
  calc
    _ = 768*3^b*2^d*(3^p*3^a) := by ac_rfl
    _ ≤ _ := l
    _ < 769*3^a*2^u*(2^j*2^d) := Nat.mul_lt_mul_of_pos_right cociente
      (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    _ = _ := by ac_rfl

theorem saltos {j p : Nat} (m : Cerca j p) :
    Cerca (j+485) (p+306) ∨ Cerca (j+1054) (p+665) :=
  retorno m (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cortes {j p : Nat} (m : Cerca j p) :
    Cerca (j+24727) (p+15601) ∨ Cerca (j+25781) (p+16266) :=
  retorno m (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem alcanzar (l : Nat) : ∃ j p, l≤j ∧ j<l+1054 ∧ Cerca j p := by
  induction l with
  | zero => exact ⟨0,0,by decide,by decide,by constructor <;> decide⟩
  | succ l ih =>
    obtain ⟨j,p,a,b,c⟩ := ih
    by_cases h : l+1≤j
    · exact ⟨j,p,h,by omega,c⟩
    rcases saltos c with t|t
    · exact ⟨_,_,by omega,by omega,t⟩
    exact ⟨_,_,by omega,by omega,t⟩

theorem fases {p j w : Nat} (m : Cerca j p)
    (b : 999999*2^(21+j)<1000000*3^w)
    (t : 2*3^w<17*2^(21+j)) :
    (w=14+p ∧ 36*2^(21+j)≤16*3^w ∧ 16*3^w<37*2^(21+j)) ∨
    (w=15+p ∧ 109*2^(21+j)≤16*3^w ∧ 16*3^w<110*2^(21+j)) := by
  unfold Cerca at m
  rw [Nat.pow_add 2 21] at b t ⊢
  have l : 14+p≤w := by
    apply Classical.byContradiction
    intro h
    have u := Nat.pow_le_pow_right (by decide : 0<3) (by omega : w≤13+p)
    rw [Nat.pow_add 3 13] at u
    omega
  have h : w≤15+p := by
    apply Classical.byContradiction
    intro h
    have u := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 16+p≤w)
    rw [Nat.pow_add 3 16] at u
    omega
  rcases (show w=14+p ∨ w=15+p by omega) with e|e
  · left; rw [e,Nat.pow_add 3 14]; omega
  · right; rw [e,Nat.pow_add 3 15]; omega


def cuota (r d L : Nat) := 2^(r*L/10000+d)

theorem producto {r d L g x y : Nat} (h : g≤L) (a : 2*x≤2^(r*g/10000))
    (b : y≤cuota r d (L-g)) : 2*(x*y)≤cuota r d L := by
  unfold cuota at *
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul a b)
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have e : r*g+r*(L-g)=r*L := by rw [← Nat.mul_add, Nat.add_sub_of_le h]
  omega

theorem induccion {r d : Nat} {N : Nat → Nat}
    (base : ∀ l≤25781, N l≤cuota r d l)
    (a : 2*N 24727 ≤ 2^(r*24727/10000))
    (b : 2*N 25781 ≤ 2^(r*25781/10000))
    (paso : ∀ l, 25781<l →
      N l ≤ N 24727*N (l-24727) + N 25781*N (l-25781)) :
    ∀ l, N l ≤ cuota r d l := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases c : l≤25781
    · exact base l c
    have u := producto (L:=l) (by omega : 24727≤l) a (ih (l-24727) (by omega))
    have v := producto (L:=l) (by omega : 25781≤l) b (ih (l-25781) (by omega))
    have w := paso l (by omega)
    omega


#print axioms saltos
#print axioms cortes
#print axioms alcanzar
#print axioms fases
#print axioms induccion
end Franjas.Frecuencia
