import ReglaImpar

/-! Procedimiento para certificar, dentro de cada progresión, todas las
subprogresiones que aceptan Cita en la primera fecha del padre. -/
namespace SoporteImpar
open Salidas Reinicios FechaImpar ReglaImpar
set_option maxHeartbeats 2200000

abbrev Restos := List (Nat × Nat)
def En (rs : Restos) (n : Nat) := ∃ e ∈ rs, n%e.1=e.2

inductive Arbol where
  | vacio
  | cubre (l m : Nat)
  | ramas (a b c : Arbol)

def acepta (rs : Restos) (n k : Nat) : Bool :=
  rs.any (fun e => decide (n%e.1=e.2 ∧ k%e.1=0))

def fuera (rs : Restos) (n k : Nat) : Bool :=
  rs.all (fun e => decide (n%(k.gcd e.1) ≠ e.2%(k.gcd e.1)))

theorem alzar_resto {a n k : Nat} (h : a ∣ k) (v : Nat) :
    (n+k*v)%a = n%a := by
  obtain ⟨u,rfl⟩ := h
  rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem dentro {rs : Restos} {n k : Nat} (h : acepta rs n k=true) (v : Nat) :
    En rs (n+k*v) := by
  obtain ⟨e,he,c⟩ := List.any_eq_true.mp h
  rw [decide_eq_true_eq] at c
  exact ⟨e,he,(alzar_resto (Nat.dvd_of_mod_eq_zero c.2) v).trans c.1⟩

theorem afuera {rs : Restos} {n k : Nat} (h : fuera rs n k=true) (v : Nat) :
    ¬ En rs (n+k*v) := by
  rintro ⟨e,he,c⟩
  have no := List.all_eq_true.mp h e he
  rw [decide_eq_true_eq] at no
  apply no
  rw [← c,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _),
      alzar_resto (Nat.gcd_dvd_left _ _) v]

def control (rs : Restos) (d h : Nat) : Arbol → Nat → Nat → Bool
  | .vacio,n,k =>
    let b := k/2^h
    fuera rs n k &&
    decide (k=2^h*b ∧ b%2=0 ∧ peso h n=d+1 ∧ iterar h n%2=1) &&
    cerrado 32 (3*d+1) n k (iterar h n) (3^(d+1)*b)
  | .cubre l m,n,k =>
    let b := k/2^h
    acepta rs n k &&
    decide (k*1=2^h*b ∧ b%2=0 ∧ 3^(d+1)*b=3^peso l m*2 ∧
      peso h n=d+1 ∧ iterar h n%2=1 ∧ 0<m ∧ m<n ∧ 2^l*2≤k*1 ∧
      peso l m≤3*d+1 ∧ iterar l m=iterar h n)
  | .ramas r s t,n,k =>
    control rs d h r n (3*k) && control rs d h s (n+k) (3*k) &&
      control rs d h t (n+2*k) (3*k)

theorem mismo {p n h j : Nat} (a : peso h n = p) (i : iterar h n%2=1)
    (b : peso j n = p) : j ≤ h := by
  by_cases c : j≤h
  · exact c
  have e : j=h+1+(j-(h+1)) := by omega
  rw [e,junta,peso_ultimo,i,a] at b
  omega

theorem hueco {h n k d b : Nat} (r : k=2^h*b) (par : b%2=0)
    (p : peso h n=d+1) (i : iterar h n%2=1)
    (pr : cerrado 32 (3*d+1) n k (iterar h n) (3^(d+1)*b)=true)
    (v : Nat) : ¬ Cita (n+k*v) d := by
  have eq := alzar h n (b*v)
  rw [← Nat.mul_assoc (2^h) b, ← r,p, ← Nat.mul_assoc (3^(d+1)) b] at eq
  have im : iterar h (n+k*v)%2=1 := by
    rw [eq.1,Nat.add_mod,Nat.mul_mod _ v,Nat.mul_mod _ b,par,i]
    simp
  rintro ⟨j,m,l,u,y,_,peque,pm,e⟩
  have a := mismo eq.2 im u
  have c := mismo u y eq.2
  rw [show j=h by omega,eq.1] at e
  exact Nat.not_le_of_lt peque (no_menor pr pm e)

theorem exacto {rs : Restos} {d h n k : Nat} {a : Arbol}
    (hc : control rs d h a n k=true) (v : Nat) :
    Cita (n+k*v) d ↔ En rs (n+k*v) := by
  induction a generalizing n k v with
  | vacio =>
    simp only [control,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨f,r,par,p,i⟩,pr⟩ := hc
    exact iff_of_false (hueco r par p i pr v) (afuera f v)
  | cubre l m =>
    simp only [control,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨f,r,par,gan,p,i,em,mn,mm,pm,y⟩ := hc
    have w := superior _ _ _ _ _ _ _ 1 2 r par gan p i em mn mm pm y v
    rw [Nat.mul_one] at w
    exact iff_of_true w (dentro f v)
  | ramas a b c ra rb rc =>
    simp only [control,Bool.and_eq_true] at hc
    have casos : v%3=0 ∨ v%3=1 ∨ v%3=2 := by omega
    rcases casos with h0|h1|h2
    · have : n+k*v=n+(3*k)*(v/3) := by
        rw [Nat.mul_comm 3, Nat.mul_assoc k, show 3*(v/3)=v by omega]
      rw [this]
      exact ra hc.1.1 _
    · have : n+k*v=n+k+(3*k)*(v/3) := by
        rw [Nat.mul_comm 3, Nat.mul_assoc k, Nat.add_assoc n k, ← Nat.mul_one k]
        have hj : v=1+3*(v/3) := by omega
        exact congrArg (fun t => n+(k*1)*t) hj |>.trans (by simp [Nat.mul_add])
      rw [this]
      exact rb hc.1.2 _
    · have : n+k*v=n+2*k+(3*k)*(v/3) := by
        rw [Nat.mul_comm 3, Nat.mul_assoc k, Nat.mul_comm 2 k, Nat.add_assoc n,
            ← Nat.mul_add, show 2+3*(v/3)=v by omega]
      rw [this]
      exact rc hc.2 _

end SoporteImpar
#print axioms SoporteImpar.hueco
#print axioms SoporteImpar.exacto
