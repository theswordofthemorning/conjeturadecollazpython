import CodexBAvocetasSoloUnaFranjaYConHuecos

/- Codex B · R861 · Avocetas. Con peso tres en cada par y uno en cada impar, la masa de una vuelta vale 4^d para un paso impar. Un intervalo mayor controla toda progresión de paso positivo. -/
namespace CodexBAvocetasElPesoDeLosPares
open Salidas (T iterar)
open Reinicios (peso)
open Finset
open CodexBAvocetasPesoDeUnaPalabra (reparte avanza)
open CodexBAvocetasSoloLosTramosQueConfluyen (mira Filtro)
attribute [local irreducible] Salidas.T Reinicios.peso Salidas.iterar
variable {a m d L R i x : ℕ}

def pares (n x : ℕ) := 3^(n-peso n x)

theorem paso (n a m i : ℕ) :
    pares (n+1) (a+m*(2*i))=(if a%2=0 then 3 else 1)*
      pares n (T a+(3^(a%2)*m)*i) := by
  have u := CodexBAvocetasDosRazones.pocos n (T a+(3^(a%2)*m)*i)
  have t : (a+m*(2*i))%2=a%2 := by rw [show a+m*(2*i)=a+2*(m*i) by ring];omega
  rw [pares,pares,peso,t,avanza]
  split
  next h =>
    rw [h,zero_add,show n+1-peso n (T a+3^0*m*i)=n-peso n (T a+3^0*m*i)+1 by rw [h] at u;omega,
        pow_succ']
  next h =>
    rw [show a%2=1 by omega,Nat.add_comm 1 (peso ..),Nat.add_sub_add_right,one_mul]

theorem vuelta (n a m : ℕ) (u : Odd m) :
    ∑ i ∈ range (2^n),pares n (a+m*i)=4^n := by
  induction n generalizing a m with
  | zero => simp [pares,peso]
  | succ n ih =>
    have z (b : ℕ) :
        ∑ i ∈ range (2^n),pares (n+1) (b+m*(2*i)) =
          (if b%2=0 then 3 else 1)*4^n := by
      simp only [paso,←mul_sum]
      rw [ih _ _ (((by decide : Odd (3:ℕ)).pow).mul u)]
    rw [pow_succ' 2,reparte,z]
    have e : ∀ i,a+m*(2*i+1)=a+m+m*(2*i) := fun _=>by ring
    simp only [e]
    rw [z,pow_succ]
    have g := Nat.odd_iff.mp u
    split_ifs <;> omega

theorem vueltas (d n : ℕ) :
    ∑ i ∈ range (n*2^d),pares d i=n*4^d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.succ_mul]
    simpa using congrArg (n*4^d+·) (vuelta d (n*2^d) 1 (by decide))

theorem dentro (p : 0<m) (a d : ℕ) :
    ∑ i ∈ range (2^d),pares d (a+m*i)≤(a+m)*4^d := by
  have g : Set.InjOn (fun i=>a+m*i) (range (2^d)) := by
    intro i _ j _ b
    exact Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel b)
  rw [←sum_image g,←vueltas d (a+m)]
  refine sum_le_sum_of_subset ?_
  intro i u
  obtain ⟨j,v,rfl⟩ := mem_image.mp u
  rw [mem_range,add_mul]
  exact Nat.add_lt_add_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity))
    (Nat.mul_lt_mul_of_pos_left (mem_range.mp v) p)

end CodexBAvocetasElPesoDeLosPares
#print axioms CodexBAvocetasElPesoDeLosPares.paso
#print axioms CodexBAvocetasElPesoDeLosPares.vuelta
#print axioms CodexBAvocetasElPesoDeLosPares.vueltas
#print axioms CodexBAvocetasElPesoDeLosPares.dentro
