/- También se permiten inversas de pendiente completa que nunca son menores. -/
import UnicoDerecho
import ArbolFinito
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5000000

def extrema (n h r : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | k+1, j, p, y =>
    if j+p>h+3 then true else
    ((9*2^h < 2^j*3^p || (j==h+3 && y==r && p==0) ||
      (2^j*3^p == 9*2^h && decide (n≤y))) &&
     extrema n h r k (j+1) p (2*y) &&
     (p==0 || y%3 != 2 || extrema n h r k (j+1) (p-1) ((2*y-1)/3)))

theorem inversion {n h r k j p y m i t : Nat} (a : extrema n h r k j p y = true)
    (l : iterar i m = y + 2^j*3^p*t) (w : peso i m ≤ p)
    (c : 2^(j+i)*3^(p-peso i m) ≤ 9*2^h) :
    m < n+9*2^h*t → m = r+2^(h+3)*t ∧ j+i = h+3 := by
  induction k generalizing i j p y with
  | zero => simp [extrema] at a
  | succ k ih =>
    have b := cabe w c
    rw [extrema, if_neg (by omega)] at a
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at a
    obtain ⟨⟨salida,par⟩,impar⟩ := a
    cases i with
    | zero =>
      simp only [peso, Nat.sub_zero, Nat.add_zero] at c
      rcases salida with (menor | ⟨⟨v,rfl⟩,rfl⟩) | ⟨e,o⟩
      · omega
      · rw [iterar,Nat.pow_zero,Nat.mul_one,v] at l
        exact fun _ => ⟨l,v⟩
      · rw [iterar,e] at l
        omega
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

def Exige (n h p x m : Nat) : Prop :=
  ∀ z j, z<n → Alcanza h p x z j → z=m ∧ j=h+3

theorem deTabla {n h r k p y : Nat} (b : extrema n h r k 0 p y = true) (t : Nat) :
    Exige (n+9*2^h*t) h p (y+3^p*t) (r+2^(h+3)*t) := by
  intro z j l a
  have u := inversion (m:=z) (i:=j) (t:=t) b (by simpa using a.1)
    a.2.1 (by simpa using a.2.2) l
  simpa using u

attribute [local irreducible] iterar peso T

theorem quitaIndice {n h p x m t : Nat}
    (b : Exige (n+9*2^h*t) h p (x+3^p*t) (m+2^(h+3)*t)) :
    Exige n h p x m := by
  intro z j l a
  have c := Nat.mul_le_mul_right t a.2.2
  have g : Alcanza h p (x+3^p*t) (z+2^j*3^(p-peso j z)*t) j := by
    unfold Alcanza
    rw [Nat.mul_assoc (2^j),(alzar j z _).1,(alzar j z _).2,a.1,
        ←Nat.mul_assoc (3^peso j z),←Nat.pow_add,Nat.add_sub_of_le a.2.1]
    exact ⟨rfl,a.2⟩
  obtain ⟨e,u⟩ := b _ _ (by omega) g
  rw [Tardia.exponente a u,Nat.sub_self,Nat.pow_zero,Nat.mul_one,u] at e
  exact ⟨by omega,u⟩

#print axioms deTabla
#print axioms quitaIndice
end RamaImpar.Extremos
