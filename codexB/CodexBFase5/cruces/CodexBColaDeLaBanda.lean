import CodexBCuentaDeLaBanda

/- Codex B · La falta de entrada tiene coste exponencial.
   Se cuenta en cada progresión, antes de tomar límites. -/
namespace CodexBColaDeLaBanda
open Salidas (T iterar)
open Reinicios (peso)
open CodexBResiduoTrazo (avanza modulo)
open CodexBLectorDeBanda (Test bloque busca lectura)
open CodexBCuentaDeLaBanda (unos ley entran cantidad)
open CodexBPrimeraBanda (signo Acierto aplica grande)
open CodexBProlongaLaAltura (altas)
open Finset
attribute [local irreducible] T iterar peso
variable {y n m j : ℕ}
set_option maxHeartbeats 2000000

def quedan : ℕ → ℕ → ℕ → ℕ
  | 0,p,q => if p<2*q then 0 else 1
  | n+1,p,q => if p<2*q then 0 else
    quedan n p (2*q)+quedan n (3*p) (2*q)

theorem juntos (n p q : ℕ) : entran n p q+quedan n p q=2^n := by
  induction n generalizing p q with
  | zero => rw [entran,quedan];split <;> rfl
  | succ n ih =>
    rw [entran,quedan]
    split
    · omega
    have := ih p (2*q)
    have := ih (3*p) (2*q)
    rw [pow_succ];omega

theorem dos (x y : ℕ) : 2*(x+y)^2≤6*x^2+3*y^2 := by
  have e : 2*((x:ℤ)+y)^2≤6*(x:ℤ)^2+3*(y:ℤ)^2 := by nlinarith [sq_nonneg (2*(x:ℤ)-y)]
  exact_mod_cast e

theorem cola (n p q : ℕ) : 2*q*4^n*(quedan n p q)^2≤p*15^n := by
  induction n generalizing p q with
  | zero =>
    rw [quedan]
    split
    · simp
    simp;omega
  | succ n ih =>
    rw [quedan]
    split
    · simp
    let x := quedan n p (2*q)
    let y := quedan n (3*p) (2*q)
    calc
      _ = (2*(2*q)*4^n)*(2*(x+y)^2) := by rw [pow_succ];ring
      _ ≤ (2*(2*q)*4^n)*(6*x^2+3*y^2) := Nat.mul_le_mul_left _ (dos _ _)
      _ = 6*(2*(2*q)*4^n*x^2)+3*(2*(2*q)*4^n*y^2) := by ring
      _ ≤ 6*(p*15^n)+3*(3*p*15^n) := Nat.add_le_add
        (Nat.mul_le_mul_left 6 (ih _ _)) (Nat.mul_le_mul_left 3 (ih _ _))
      _ = _ := by rw [pow_succ];ring

def prueba (F : Test) (j n y : ℕ) := busca F n (3^peso j y) (2^j) (iterar j y)

theorem cualquiera {F : Test} {N M : ℕ} (L : ∀ u, ley F (u+N) (M*2^u)) (r j h n : ℕ) :
    ley (fun t=>prueba F j n (r+modulo j h*t)) (n+N)
        (M*entran n (3^peso j r) (2^j)) := by
  intro z d l
  have g : (3^(h+peso j r)*d)%2=1 := by
    have o : Odd d := Nat.odd_iff.mpr l
    exact Nat.odd_iff.mp ((Odd.pow (by decide : Odd (3:ℕ))).mul o)
  rw [←CodexBCuentaDeLaBanda.visita L n (3^peso j r) (2^j)
      (iterar j r+3^(h+peso j r)*z) _ g]
  apply sum_congr rfl
  intro i _
  have eq : prueba F j n (r+modulo j h*(z+d*i)) =
      busca F n (3^peso j r) (2^j)
        (iterar j r+3^(h+peso j r)*z+3^(h+peso j r)*d*i) := by
    rw [prueba,(avanza _ _ _ _).1,(avanza _ _ _ _).2,mul_add (3^_),←add_assoc,←mul_assoc (3^_)]
  exact congrArg (fun b : Bool=>if b then 1 else (0:ℕ)) eq

def lee (j n m y : ℕ) := busca (bloque m) n (3^peso j y) (2^j) (iterar j y)

theorem exacto (r j h n m : ℕ) :
    ley (fun t=>lee j n m (r+modulo j h*t)) (n+(m+5))
        ((2^m-1)*entran n (3^peso j r) (2^j)) :=
  cualquiera (CodexBCuentaDeLaBanda.sello m) r j h n

theorem efectivo (e : altas j y) (v : 2^(j+n+1)*(j+n+1)≤y)
    (b : lee j n m y=true) :
    ∃ d≤j+n, ∃ a<4+m, signo j d a y ∧ Acierto d a y := by
  obtain ⟨d,l,a,g,t⟩ := (lectura n m j y).mp b
  have p : 2^(d+1)*(d+1)≤y := le_trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)) v
  exact ⟨d,l,a,g,t,aplica e t (grande e t.1 p)⟩

end CodexBColaDeLaBanda
#print axioms CodexBColaDeLaBanda.juntos
#print axioms CodexBColaDeLaBanda.cola
#print axioms CodexBColaDeLaBanda.exacto
#print axioms CodexBColaDeLaBanda.efectivo
#print axioms CodexBColaDeLaBanda.cualquiera
