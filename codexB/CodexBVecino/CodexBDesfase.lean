import VueltaVecina

/- Codex B · Reuniones a relojes distintos que devuelven el mismo
   visitante de la racha. s puede ser cualquier prefijo inicial de unos. -/
namespace CodexBDesfase
open Salidas Reinicios VueltaVecina

/-- Deshacer d pasos, con compensación 3^(d-e), equivale a
    adelantar d sitios el reloj de x+1-2^e. -/
theorem identidad {x y s u d e : Nat} (h : x+1=2^s*u)
    (he : e≤d) (hd : d≤s) (hy : 2^d*(y+1)=3^(d-e)*(x+1)) :
    iterar (s-d) y=iterar s (x+1-2^e) := by
  have t : y+1=2^(s-d)*(3^(d-e)*u) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d)
    rw [hy,h,←Nat.mul_assoc (2^d),←Nat.pow_add,Nat.add_sub_of_le hd,Nat.mul_left_comm]
  have a:=repetir vuelta1 (s-d) y (3^(d-e)*u) t
  rw [Nat.one_mul,←Nat.mul_assoc,←Nat.pow_add,show s-d+(d-e)=s-e by omega,
      ←escalon h (Nat.le_trans he hd)] at a
  exact Nat.add_right_cancel a

theorem prolongar {x y s u d e j : Nat} (h : x+1=2^s*u)
    (he : e≤d) (hd : d≤s) (hy : 2^d*(y+1)=3^(d-e)*(x+1)) (l : s≤j) :
    iterar (j-d) y=iterar j (x+1-2^e) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le l
  rw [show s+k-d=s-d+k by omega,sumar (s-d) k,identidad h he hd hy,sumar s k]

/-- Con e par, el primer signo empareja los exponentes sucesivos. -/
theorem fusion {x y s u d k j : Nat} (h : x+1=2^s*u)
    (hu : u%2=1) (hk : k%2=0) (he : k+2≤d) (hd : d≤s)
    (hy : 2^d*(y+1)=3^(d-(k+2))*(x+1)) (l : s+2≤j) :
    iterar j x=iterar j (x-1) ∨ iterar (j-d) y=iterar j (x+1-2^(k+1)) := by
  rw [prolongar h he hd hy (by omega : s≤j)]
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le l
  simp only [sumar (s+2) t]
  rcases parejas h hu (by omega : k+2≤s) hk with a|a
  · exact Or.inl (congrArg (iterar t) a)
  exact Or.inr (congrArg (iterar t) a.symm)

theorem cinco {x y s u j : Nat} (h : x+1=2^s*u) (hu : u%2=1) (hs : 5≤s)
    (hy : 32*(y+1)=27*(x+1)) (l : s+2≤j) :
    iterar (j-5) y=iterar j x → iterar j (x-1)=iterar j x := by
  intro e
  rcases fusion (k:=0) (d:=5) (y:=y) h hu rfl (by decide) hs hy l with a|a
  · exact a.symm
  rw [show x+1-2^(0+1)=x-1 by omega] at a
  exact a.symm.trans e

theorem diez {x y s u j : Nat} (h : x+1=2^s*u) (hu : u%2=1) (hs : 10≤s)
    (hy : 1024*(y+1)=729*(x+1)) (l : s+2≤j) :
    iterar (j-10) y=iterar j x →
    iterar j (x-1)=iterar j x ∨ iterar j (x-7)=iterar j x := by
  intro e
  rcases fusion (k:=2) (d:=10) (y:=y) h hu rfl (by decide) hs hy l with a|a
  · exact Or.inl a.symm
  rw [show x+1-2^(2+1)=x-7 by omega] at a
  exact Or.inr (a.symm.trans e)

#print axioms identidad
#print axioms prolongar
#print axioms fusion
#print axioms cinco
#print axioms diez
end CodexBDesfase
