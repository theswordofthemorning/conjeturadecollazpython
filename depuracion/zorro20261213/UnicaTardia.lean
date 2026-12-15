/- Ratón y Leonas. Verificar que la única inversa admisible consume
   el presupuesto máximo de tres pasos adicionales. -/
import AntesDeBajar
namespace RamaImpar.Tardia
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000

def unica (h r : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | k+1, j, p, y =>
    if j+p>h+3 then true else
    ((9*2^h < 2^j*3^p || (j==h+3 && y==r && p==0)) &&
     unica h r k (j+1) p (2*y) &&
     (p==0 || y%3 != 2 || unica h r k (j+1) (p-1) ((2*y-1)/3)))

theorem soloTardia {h r k j p y m i t : Nat} (a : unica h r k j p y = true)
    (l : iterar i m = y + 2^j*3^p*t) (w : peso i m ≤ p)
    (c : 2^(j+i)*3^(p-peso i m) ≤ 9*2^h) :
    m = r+2^(h+3)*t ∧ j+i = h+3 := by
  induction k generalizing i j p y with
  | zero => simp [unica] at a
  | succ k ih =>
    have b := cabe w c
    rw [unica, if_neg (by omega)] at a
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at a
    obtain ⟨⟨salida,par⟩,impar⟩ := a
    cases i with
    | zero =>
      simp only [peso, Nat.sub_zero, Nat.add_zero] at c
      rcases salida with menor | ⟨⟨v,rfl⟩,rfl⟩
      · omega
      rw [iterar,Nat.pow_zero,Nat.mul_one,v] at l
      exact ⟨l,v⟩
    | succ i =>
      rw [(ultimo i m).1] at l
      rw [(ultimo i m).2] at w c
      rw [show j+i.succ=j+1+i by omega] at c ⊢
      rcases marcha (iterar i m) with ⟨e,f⟩|⟨e,f⟩
      · rw [e, Nat.add_zero] at w c
        apply ih par _ w c
        rw [f,l,Nat.mul_add,Nat.pow_succ']
        ac_rfl
      · have pos : 0<p := by omega
        obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
        subst p
        rw [e, Nat.succ_eq_add_one q, Nat.add_sub_add_right] at c
        rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm (2^j) 3, Nat.mul_assoc 3,
            Nat.mul_assoc 3] at l
        have u : y%3=2 := by omega
        rcases impar with (no|no)|inv
        · omega
        · omega
        rw [Nat.succ_eq_add_one q, Nat.add_sub_cancel] at inv
        refine ih inv ?_ (by omega) c
        simp only [Nat.pow_succ', Nat.mul_assoc] at l ⊢
        omega

theorem leerTardia {h r k p y m j t : Nat} (b : unica h r k 0 p y = true)
    (a : Alcanza h p (y+3^p*t) m j) : m=r+2^(h+3)*t ∧ j=h+3 := by
  have u := soloTardia (m:=m) (i:=j) (t:=t) b (by simpa using a.1)
    a.2.1 (by simpa using a.2.2)
  simpa using u

def origen (t : Nat) := 9426031+9*2^21*t
def menor (t : Nat) := 8378695+2^24*t
def indice (s : Nat) := 186229%2^s

def comprueba (s : Nat) : Bool :=
  let t := indice s
  let n := origen t
  let x := iterar (21+s) n
  decide (2^s ∣ iterar 21 n+1) &&
    limpia (21+s) n (26+s) 0 (16+s) x &&
    unica (21+s) (menor t) (26+s) 0 (17+s) (3*x+2)

set_option maxHeartbeats 85000000 in
theorem tabla : (List.range 19).all comprueba=true := by decide +kernel

#print axioms leerTardia
#print axioms tabla

end RamaImpar.Tardia
