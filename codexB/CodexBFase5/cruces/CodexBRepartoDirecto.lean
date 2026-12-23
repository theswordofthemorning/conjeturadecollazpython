import CodexBRelojMitad

/- Codex B · Promedios exactos en todas las palabras de d bits.
   El exceso aditivo medio de T^d sobre la parte lineal es d/4. -/
namespace CodexBRepartoDirecto
open Salidas Reinicios Finset CodexBTrazo CodexBTamanoSocio
variable {d x : ℕ}

def exceso (d x : ℕ) := 2^d*iterar d x-3^peso d x*x
def marca (a b d x : ℕ) := a^(peso d x)*b^(d-peso d x)

theorem entera (d x : ℕ) :
    2^d*iterar d x=3^peso d x*x+exceso d x := by
  exact (Nat.add_sub_of_le (BasesPadres.cota d x)).symm

theorem paso (d x : ℕ) :
    exceso (d+1) x=3^(iterar d x%2)*exceso d x + 2^d*(iterar d x%2) := by
  have b : 2*iterar (d+1) x=3^(iterar d x%2)*iterar d x + iterar d x%2 := by
    rw [sumar,iterar,iterar]
    rcases Nat.mod_two_eq_zero_or_one (iterar d x) with l|l <;>
      rw [l] <;> unfold T <;> split <;> omega
  have e : peso (d+1) x=peso d x+iterar d x%2 := by rw [Cota.sumaPeso];simp [peso]
  apply Nat.add_left_cancel (n:=3^peso (d+1) x*x)
  rw [←entera,pow_succ,mul_assoc,b,e,pow_add]
  calc
    _ = 3^(iterar d x%2)*(2^d*iterar d x)+2^d*(iterar d x%2) := by ring
    _ = _ := by rw [entera];ring

theorem par (d x : ℕ) :
    (iterar d x%2=0 ∧ iterar d (2^d+x)%2=1) ∨
    (iterar d x%2=1 ∧ iterar d (2^d+x)%2=0) := by
  have h := alzar d x 1
  rw [mul_one,mul_one,add_comm x] at h
  have u : (3^peso d x)%2=1 := by
    rw [Nat.pow_mod,show 3%2=1 by decide,one_pow];decide
  rw [h.1]
  omega

theorem repeticion (d x : ℕ) : exceso d (2^d+x)=exceso d x := by
  have h := alzar d x 1
  rw [mul_one,mul_one,add_comm x] at h
  apply Nat.add_left_cancel (n:=3^peso d (2^d+x)*(2^d+x))
  rw [←entera,h.1,h.2,mul_add,entera]
  ring

theorem pareja (d x : ℕ) :
    exceso (d+1) x+exceso (d+1) (2^d+x) = 4*exceso d x+2^d := by
  rw [paso,paso,repeticion]
  rcases par d x with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> ring

theorem exacto (d : ℕ) :
    4*(∑ x ∈ range (2^d), exceso d x) = d*(2^d*2^d) := by
  induction d with
  | zero => simp [exceso,iterar,peso]
  | succ d ih =>
    rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib]
    simp_rw [pareja]
    rw [sum_add_distrib,←mul_sum,ih,sum_const,card_range,smul_eq_mul]
    ring

theorem abre (a b d x : ℕ) :
    marca a b (d+1) x=marca a b d x*(if iterar d x%2=1 then a else b) := by
  have h := CodexBTrazo.cota d x
  unfold marca
  rw [Cota.sumaPeso,show peso 1 (iterar d x)=iterar d x%2 by simp [peso]]
  split
  · rename_i g
    rw [g,show d+1-(peso d x+1)=d-peso d x by omega,pow_succ];ring
  · rename_i g
    rw [show iterar d x%2=0 by omega,add_zero,show d+1-peso d x=d-peso d x+1 by omega,
      pow_succ]
    ring

theorem una (a b d x : ℕ) :
    marca a b (d+1) x+marca a b (d+1) (2^d+x)=marca a b d x*(a+b) := by
  have h := alzar d x 1
  rw [mul_one,mul_one,add_comm x] at h
  have q : marca a b d (2^d+x)=marca a b d x := by unfold marca;rw [h.2]
  rw [abre,abre,q]
  rcases par d x with ⟨u,v⟩|⟨u,v⟩ <;> simp only [u,v,ite_true,ite_false,zero_ne_one] <;> ring

theorem binomio (a b d : ℕ) : ∑ x ∈ range (2^d), marca a b d x=(a+b)^d := by
  induction d with
  | zero => simp [marca,peso]
  | succ d ih =>
    rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib]
    simp_rw [una]
    rw [←sum_mul,ih,pow_succ]

end CodexBRepartoDirecto
#print axioms CodexBRepartoDirecto.exacto
#print axioms CodexBRepartoDirecto.binomio
