import CodexBFilasDescenso

/- Codex B · R115. La rejilla de denominador d se representa por sus
   numeradores. Distancia entera entre a/d y b/d equivale a a ≡ b [MOD d].
   Dos viajeros alineados, que llegan a igual hora con pesos consecutivos,
   fuerzan integridad del destino. -/
namespace CodexBAlineacion
open Salidas (iterar T)
open Reinicios (peso)
open CodexBTrazo (Trazo)
variable {d x y z a b i j p q : ℕ}

def U (d x : ℕ) := if x%2=0 then x/2 else (3*x+d)/2
def llega (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => llega d n (U d x)
def impares (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x%2+impares d n (U d x)

def Brazo (d i p x z : ℕ) := llega d i x=z ∧ impares d i x=p
def Par (d j p a b z : ℕ) :=
  Brazo d j p a z ∧ Brazo d j (p+1) b z ∧ a ≡ b [MOD d]

theorem paso (o : Odd d) (x : ℕ) : 2 * U d x ≡ 3^(x%2)*x [MOD d] := by
  obtain ⟨k,f⟩ := o
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [U,h,ite_eq_left rfl,pow_zero,one_mul,show 2*(x/2)=x by omega]
  rw [U,h,ite_eq_right (by decide : ¬1=0),pow_one,show 2*((3*x+d)/2)=3*x+d by omega]
  simp [Nat.ModEq]

theorem formula (o : Odd d) (n x : ℕ) :
    2^n*llega d n x ≡ 3^(impares d n x)*x [MOD d] := by
  induction n generalizing x with
  | zero => simp [llega,impares,Nat.ModEq]
  | succ n f =>
    rw [impares,llega,pow_succ',pow_add,mul_assoc]
    have h := ((f (U d x)).mul_left 2).trans
      (show 2*(3^(impares d n (U d x))*U d x) ≡
        3^(x%2)*3^(impares d n (U d x))*x [MOD d] from by
          rw [mul_left_comm 2, mul_comm (3^(x%2)) (3^(impares d n (U d x))),mul_assoc]
          exact (paso o x).mul_left _)
    exact h

theorem punto (o : Odd d) (e : Brazo d i p x z) : 2^i*z ≡ 3^p*x [MOD d] := by
  have f := formula o i x
  rwa [e.1,e.2] at f

theorem entero (o : Odd d) (c : Nat.Coprime d 3) :
    d∣llega d i x ↔ d∣x := by
  have h := (formula o i x).dvd_iff (dvd_refl _)
  constructor
  · exact fun k=>(c.pow_right _).dvd_of_dvd_mul_left (h.mp (dvd_mul_of_dvd_right k _))
  exact fun k=>((Nat.coprime_two_left.mpr o).symm.pow_right _).dvd_of_dvd_mul_left
    (h.mpr (dvd_mul_of_dvd_right k _))

theorem comun (o : Odd d) (e : Brazo d i p a z) (f : Brazo d j q b z)
    (v : a ≡ b [MOD d]) : 2^i*3^q*z ≡ 2^j*3^p*z [MOD d] := by
  rw [mul_comm (2^i),mul_assoc,mul_comm (2^j),mul_assoc]
  refine ((punto o e).mul_left (3^q)).trans (?_ : _ ≡ _ [MOD d])
  rw [mul_left_comm]
  exact ((v.mul_left (3^q)).trans (punto o f).symm).mul_left _

theorem consecutivos (o : Odd d) (f : Par d j p a b z) : d∣z := by
  have h := (punto o f.1).trans
    (f.2.2.mul_left (3^p))
  have v := punto o f.2.1
  rw [pow_succ',mul_assoc] at v
  have s := v.trans (h.symm.mul_left 3)
  have a₁ : (2^j*z)+0 ≡ 2^j*z+2*(2^j*z) [MOD d] := by
    rw [add_zero,show 2^j*z+2*(2^j*z)=3*(2^j*z) by ring]
    exact s
  have q := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ a₁).symm
  rw [←mul_assoc,←pow_succ'] at q
  exact ((Nat.coprime_two_left.mpr o).symm.pow_right _).dvd_of_dvd_mul_left q

theorem bloqueado (o : Odd d) (c : Nat.Coprime d 3) (v : ¬d∣x) (i : ℕ) :
    ¬Par d j p a b (llega d i x) :=
  fun f=>v ((entero o c).mp (consecutivos o f))

theorem uno (j x : ℕ) : llega 1 j x = iterar j x ∧ impares 1 j x=peso j x := by
  induction j generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ j h =>
    rw [llega,impares,iterar,peso,show U 1 x=T x by unfold T U;split_ifs <;> omega,
      (h (T x)).1,(h (T x)).2]
    exact ⟨rfl,by omega⟩

theorem crea (f : Trazo j p a z) (g : Trazo j (p+1) b z) : Par 1 j p a b z :=
  ⟨⟨(uno _ _).1.trans f.1,(uno _ _).2.trans f.2⟩,
   ⟨(uno _ _).1.trans g.1,(uno _ _).2.trans g.2⟩,by unfold Nat.ModEq;omega⟩

end CodexBAlineacion
#print axioms CodexBAlineacion.formula
#print axioms CodexBAlineacion.entero
#print axioms CodexBAlineacion.comun
#print axioms CodexBAlineacion.consecutivos
#print axioms CodexBAlineacion.bloqueado
#print axioms CodexBAlineacion.crea
