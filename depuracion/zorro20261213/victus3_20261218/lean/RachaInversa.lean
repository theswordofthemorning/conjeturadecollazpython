import CuatroImpares
import AdelantoImpar

/-! Un solo árbol finito para todos los prefijos de unos de longitud arbitraria.
El término w es la magnitud de la inversa formal de −1 menos uno. -/
namespace RachaInversa
open Salidas Reinicios FechaImpar AdelantoImpar
set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

-- N k es la referencia y Y k el destino antes de la racha.
structure Datos where
  a : Nat
  b : Nat
  x : Nat
  y : Nat
  e : Nat
  R : Nat

def N (d : Datos) (k : Nat) := d.a+d.b*k
def Y (d : Datos) (k : Nat) := d.x+d.y*k

def limites (d : Datos) : Bool :=
  decide (d.a≤d.x ∧ d.b≤d.y ∧ 3^d.e*d.a≤2^d.e*(2^d.R*d.x) ∧
    3^d.e*d.b≤2^d.e*(2^d.R*d.y))

def base (d : Datos) (r w : Nat) : Bool :=
  probar ⟨1,1,1⟩ 64 d.e d.a d.b (2^r*(d.x+1)-(w+1)) (2^r*d.y) 0 1

def ramas (d : Datos) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | f+1,r,w =>
    if r=d.R then true else
    base d r w && ramas d f (r+1) (2*w+1) &&
      (if w≠0 ∧ w%3=0 then ramas d f r (2*w/3) else true)

def Estado (d : Datos) (r w : Nat) := w<2^r ∧ ∃ f, ramas d f r w=true

def Rel (d : Datos) (k r w l z : Nat) :=
  2^l*(z+1+w) = 3^l*(2^r*(Y d k+1))

variable {d : Datos} {k m l j r w z : Nat}

theorem crece (m j : Nat) (c : peso j m≤l) :
    2^l*(iterar j m+1)≤3^l*(m+1) := by
  induction j generalizing m l with
  | zero =>
    rw [iterar]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  | succ j ih =>
    rw [iterar]
    rw [peso] at c
    rcases Nat.mod_two_eq_zero_or_one m with a|a
    · have t : T m≤m := by unfold T; rw [if_pos a]; omega
      exact Nat.le_trans (ih (T m) (by omega)) (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨p,rfl⟩ : ∃ p, l=p+1 := ⟨l-1,by omega⟩
    have t : 2*(T m+1)=3*(m+1) := by unfold T; rw [if_neg (by omega)]; omega
    have b := Nat.mul_le_mul_left 2 (ih (l:=p) (T m) (by omega))
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (2^p), ← Nat.pow_succ,
        Nat.mul_left_comm 2 (3^p),t,← Nat.mul_assoc (3^p),← Nat.pow_succ] at b
    exact b

theorem alto (rel : Rel d k r w l z) (c : w<2^r) :
    3^l*(2^r*Y d k)<2^l*(z+1) := by
  unfold Rel at rel
  rw [Nat.mul_add (2^l),Nat.mul_add (2^r),Nat.mul_one,Nat.mul_add (3^l)] at rel
  have a : 2^l≤3^l := Nat.pow_le_pow_left (by decide) _
  have b : 2^l*w<3^l*2^r := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left c (Nat.pow_pos (by decide))) (Nat.mul_le_mul_right _ a)
  omega

theorem menor (ok : limites d=true) (rel : Rel d k r w l z) (c : w<2^r) :
    N d k≤z := by
  have a := alto rel c
  have h := of_decide_eq_true ok
  have mn : N d k≤Y d k := Nat.add_le_add h.1 (Nat.mul_le_mul_right _ h.2.1)
  have lo : Y d k≤2^r*Y d k := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have b : 2^l*N d k<2^l*(z+1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.le_trans mn lo)) a
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left b)

theorem tope (ok : limites d=true) (rel : Rel d k d.R w l (iterar j m))
    (c : w<2^d.R) (mn : m<N d k) (p : peso j m≤d.e+l) : False := by
  have h := of_decide_eq_true ok
  have a := alto rel c
  have b := crece _ _ p
  have x : 3^d.e*N d k≤2^d.e*(2^d.R*Y d k) := by
    unfold N Y
    rw [Nat.mul_add,Nat.mul_add (2^_),Nat.mul_add (2^_),← Nat.mul_assoc _ d.b,
      ← Nat.mul_assoc _ d.y,← Nat.mul_assoc _ (_*d.y)]
    exact Nat.add_le_add h.2.2.1 (Nat.mul_le_mul_right _ h.2.2.2)
  have e : 3^(d.e+l)*(m+1)<2^(d.e+l)*(iterar j m+1) := by
    calc
      _ = 3^l*(3^d.e*(m+1)) := by rw [Nat.pow_add]; ac_rfl
      _ ≤ 3^l*(2^d.e*(2^d.R*Y d k)) :=
        Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ mn) x)
      _ = 2^d.e*(3^l*(2^d.R*Y d k)) := by ac_rfl
      _ < 2^d.e*(2^l*(iterar j m+1)) := Nat.mul_lt_mul_of_pos_left a (Nat.pow_pos (by decide))
      _ = _ := by rw [Nat.pow_add]; ac_rfl
  exact Nat.not_lt.mpr b e

theorem cero (h : base d r w=true) (rel : Rel d k r w 0 (iterar j m))
    (c : w<2^r) (mn : m<N d k) (p : peso j m≤d.e) : False := by
  have eq : iterar j m=2^r*(d.x+1)-(w+1)+2^r*d.y*k := by
    have lo : 2^r≤2^r*(d.x+1) := Nat.le_mul_of_pos_right _ (by omega)
    simp only [Rel,Y,Nat.pow_zero,Nat.one_mul] at rel
    rw [show d.x+d.y*k+1=d.x+1+d.y*k by omega,Nat.mul_add,← Nat.mul_assoc _ d.y] at rel
    omega
  have a := (correcto ⟨1,1,1⟩ 64 (v:=k) (t:=0) (c:=1) h mn p eq).2
  simp [Admitido] at a
  omega

end RachaInversa

namespace RachaInversa
open Salidas Reinicios FechaImpar AdelantoImpar
variable {d : Datos} {k m l j r w z : Nat}

theorem par (h : Rel d k r w l (T z)) (p : z%2=0) :
    Rel d k (r+1) (2*w+1) l z := by
  have e : z+1+(2*w+1)=2*(T z+1+w) := by unfold T; rw [if_pos p]; omega
  unfold Rel
  rw [e,Nat.mul_left_comm _ 2]
  unfold Rel at h
  rw [h,Nat.pow_succ]
  ac_rfl

theorem tres (rel : (2^l*w)%3=0) : w%3=0 := by
  induction l with
  | zero => simpa using rel
  | succ l ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at rel
    exact ih (by omega)

theorem impar (h : Rel d k r w (l+1) (T z)) (p : z%2=1) :
    w%3=0 ∧ Rel d k r (2*w/3) l z := by
  have e : 2*(T z+1+w)=3*(z+1)+2*w := by unfold T; rw [if_neg (by omega)]; omega
  unfold Rel at h
  rw [Nat.pow_succ 2,Nat.mul_assoc,e,Nat.pow_succ 3,Nat.mul_right_comm (3^l)] at h
  have g : w%3=0 := by
    rw [Nat.mul_add,Nat.mul_left_comm (2^l) 3,Nat.mul_left_comm (2^l) 2] at h
    exact tres (l:=l) (w:=w) (by omega)
  refine ⟨g,?_⟩
  unfold Rel
  rw [show 3*(z+1)+2*w=3*(z+1+2*w/3) by omega,Nat.mul_left_comm (2^l) 3] at h
  omega

theorem excluir (ok : limites d=true) (est : Estado d r w)
    (rel : Rel d k r w l (iterar j m)) (mn : m<N d k) (p : peso j m≤d.e+l) : False := by
  induction j generalizing l r w with
  | zero =>
    have q := menor ok rel est.1
    rw [iterar] at q
    omega
  | succ j ih =>
    by_cases eq : r=d.R
    · subst r
      exact tope ok rel est.1 mn p
    have c := est.1
    obtain ⟨f,a⟩ := est.2
    cases f with
    | zero => simp [ramas] at a
    | succ f =>
      rw [ramas,if_neg eq,Bool.and_eq_true,Bool.and_eq_true] at a
      cases l with
      | zero => exact cero a.1.1 rel c mn p
      | succ l =>
        rw [ultimo] at rel
        rw [peso_ultimo] at p
        rcases Nat.mod_two_eq_zero_or_one (iterar j m) with t|t
        · exact ih ⟨by rw [Nat.pow_succ]; omega, f,a.1.2⟩ (par rel t) (by omega)
        have z := impar rel t
        have b : Estado d r (2*w/3) := by
          by_cases v : w=0
          · rw [v] at est ⊢
            exact est
          have e := a.2
          rw [if_pos ⟨v,z.1⟩] at e
          exact ⟨by omega,f,e⟩
        exact ih b z.2 (by omega)

theorem sin_visita {f : Nat} (ok : limites d=true) (pasa : ramas d f 0 0=true)
    (e : 2^l*(z+1)=3^l*(Y d k+1)) (mn : m<N d k) (dest : iterar j m=z) :
    d.e+l<peso j m := by
  by_cases c : peso j m≤d.e+l
  · have r : Rel d k 0 0 l (iterar j m) := by simpa [Rel,dest] using e
    exact False.elim (excluir ok ⟨by decide,f,pasa⟩ r mn c)
  omega

end RachaInversa
#print axioms RachaInversa.sin_visita
