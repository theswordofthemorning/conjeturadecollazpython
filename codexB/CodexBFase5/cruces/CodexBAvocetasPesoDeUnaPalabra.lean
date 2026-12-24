import CodexBAvocetasCuatroDuplicaciones

/- Codex B · R700 · Avocetas. La suma de los pesos 26 por impar y 15 por par es 41^n en una vuelta de 2^n posiciones, también en progresiones de paso impar. -/
namespace CodexBAvocetasPesoDeUnaPalabra
open Salidas (T)
open Reinicios (peso)
open Finset
attribute [local irreducible] Salidas.T Reinicios.peso

def valor (n x : ℕ) := 26^peso n x*15^(n-peso n x)

theorem reparte (f : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ range (2*n),f j = (∑ i ∈ range n,f (2*i))+(∑ i ∈ range n,f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ _ (2*n),ih,sum_range_succ,sum_range_succ]
    omega

theorem avanza (a m i : ℕ) :
    T (a+m*(2*i))=T a+(3^(a%2)*m)*i := by
  unfold T
  rw [show a+m*(2*i)=a+2*(m*i) by ring,show (a+2*(m*i))%2=a%2 by omega]
  split
  next h => rw [h,pow_zero,one_mul];omega
  next h => rw [show a%2=1 by omega,pow_one,mul_assoc];omega

theorem paso (n a m i : ℕ) :
    valor (n+1) (a+m*(2*i))=(if a%2=0 then 15 else 26)*
      valor n (T a+(3^(a%2)*m)*i) := by
  have u := CodexBAvocetasDosRazones.pocos n (T a+(3^(a%2)*m)*i)
  have t : (a+m*(2*i))%2=a%2 := by rw [show a+m*(2*i)=a+2*(m*i) by ring];omega
  rw [valor,valor,peso,t,avanza]
  split
  next h =>
    rw [h,zero_add,show n+1-peso n (T a+3^0*m*i)=n-peso n (T a+3^0*m*i)+1 by rw [h] at u;omega,
        pow_succ]
    ring
  next h =>
    have r : a%2=1 := by omega
    rw [r,pow_add,Nat.add_comm 1 (peso ..),Nat.add_sub_add_right]
    ring

theorem total (n a m : ℕ) (u : Odd m) :
    ∑ i ∈ range (2^n),valor n (a+m*i)=41^n := by
  induction n generalizing a m with
  | zero => simp [valor,peso]
  | succ n ih =>
    have z (b : ℕ) :
        ∑ i ∈ range (2^n),valor (n+1) (b+m*(2*i)) =
          (if b%2=0 then 15 else 26)*41^n := by
      simp only [paso,←mul_sum]
      rw [ih _ _ (((by decide : Odd (3:ℕ)).pow).mul u)]
    rw [pow_succ' 2,reparte,z]
    have e : ∀ i,a+m*(2*i+1)=a+m+m*(2*i) := fun _=>by ring
    simp only [e]
    rw [z,pow_succ]
    have g := Nat.odd_iff.mp u
    split_ifs <;> omega

end CodexBAvocetasPesoDeUnaPalabra
#print axioms CodexBAvocetasPesoDeUnaPalabra.reparte
#print axioms CodexBAvocetasPesoDeUnaPalabra.avanza
#print axioms CodexBAvocetasPesoDeUnaPalabra.paso
#print axioms CodexBAvocetasPesoDeUnaPalabra.total
