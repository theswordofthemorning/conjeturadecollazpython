/- Fracciones vecinas y separación uniforme de pendientes. -/
import CotaEntera
namespace Franjas.Escala
set_option maxHeartbeats 4000000

def Vecinas (a b c d p q : Nat) :=
  (∃ m w, 0<m ∧ p+c*w=a*m ∧ q+d*w=b*m) ∨
  (∃ m w, 0<m ∧ p+a*w=c*m ∧ q+b*w=d*m)

def Separa (G p q : Nat) :=
  (G+1)*2^q≤G*3^p ∨ (G+1)*3^p≤G*2^q

theorem amplifica {L G X Y : Nat} (s : G≤L) (g : 0<G)
    (t : L*X≤G*Y) (m : Nat) (e : 0<m) : L*X^m≤G*Y^m := by
  have b : X≤Y := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right X s) t) g
  cases m with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ',Nat.pow_succ',←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul t (Nat.pow_le_pow_left b _)

theorem mezcla {G X Y a b c d p q m w : Nat} (g : 0<G)
    (hy : 0<Y) (s : (G+1)*X^b≤G*Y^a) (t : (G+1)*Y^c≤G*X^d)
    (e : 0<m) (u : p+c*w=a*m) (v : q+d*w=b*m) :
    (G+1)*X^q≤G*Y^p := by
  have y : Y^c≤X^d := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : G≤G+1)) t) g
  have z := Nat.pow_le_pow_left y w
  have l := amplifica (by omega) g s m e
  rw [←Nat.pow_mul,←Nat.pow_mul,←u,←v,Nat.pow_add,Nat.pow_add] at l
  rw [←Nat.pow_mul,←Nat.pow_mul] at z
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=c*w) hy)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z)) l

theorem region {G a b c d p q : Nat} (g : 0<G)
    (s : revisa a b G true) (t : revisa c d G false) (f : Vecinas a b c d p q) :
    Separa G p q := by
  have x : (G+1)*2^b≤G*3^a := comparar s
  have y : (G+1)*3^c≤G*2^d := comparar t
  rcases f with ⟨m,w,e,u,v⟩|⟨m,w,e,u,v⟩
  · exact .inl (mezcla g (by decide) x y e u v)
  exact .inr (mezcla g (by decide) y x e v u)

theorem intervaloCorto {p q : Nat} (hq : 0<q) (z : q≤148) : Separa 500 p q := by
  apply region (a:=53) (b:=84) (c:=41) (d:=65)
    (by decide) (by decide +kernel) (by decide +kernel)
  by_cases f : 53*q≤84*p
  · have pos : 41*q<65*p := by
      have t := Nat.mul_le_mul_left 65 f
      apply Nat.lt_of_not_ge
      intro w
      have y := Nat.mul_le_mul_left 84 w
      omega
    exact .inl ⟨65*p-41*q,84*p-53*q,Nat.sub_pos_of_lt pos,by omega,by omega⟩
  have h : 65*p≤41*q := by
    apply Nat.le_of_not_lt
    intro t
    have x := Nat.mul_le_mul_left 65 (show 84*p+1≤53*q from Nat.lt_of_not_ge f)
    have y := Nat.mul_le_mul_left 84 (show 41*q+1≤65*p from t)
    omega
  exact .inr ⟨53*q-84*p,41*q-65*p,Nat.sub_pos_of_lt (Nat.lt_of_not_ge f),
    by omega,by omega⟩

theorem intervaloLargo {p q : Nat} (hq : 0<q) (z : q≤1617916032) : Separa 10000000000 p q := by
  apply region (a:=623217985) (b:=987777136) (c:=397573379) (d:=630138897)
    (by decide) (by decide +kernel) (by decide +kernel)
  by_cases f : 623217985*q≤987777136*p
  · have pos : 397573379*q<630138897*p := by
      have t := Nat.mul_le_mul_left 630138897 f
      apply Nat.lt_of_not_ge
      intro w
      have y := Nat.mul_le_mul_left 987777136 w
      omega
    exact .inl ⟨630138897*p-397573379*q,987777136*p-623217985*q,Nat.sub_pos_of_lt pos,by omega,by omega⟩
  have h : 630138897*p≤397573379*q := by
    apply Nat.le_of_not_lt
    intro t
    have x := Nat.mul_le_mul_left 630138897 (show 987777136*p+1≤623217985*q from Nat.lt_of_not_ge f)
    have y := Nat.mul_le_mul_left 987777136 (show 397573379*q+1≤630138897*p from t)
    omega
  exact .inr ⟨623217985*q-987777136*p,397573379*q-630138897*p,Nat.sub_pos_of_lt (Nat.lt_of_not_ge f),
    by omega,by omega⟩

#print axioms intervaloCorto
#print axioms intervaloLargo
end Franjas.Escala
