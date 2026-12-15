/- Una visita admisible se propaga junto con su peso y da una fórmula
   afín en toda la progresión que parte del origen dado. -/
import EsperaVeintinueve
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2500000
attribute [local irreducible] iterar peso T

def Listo (n h p x : Nat) := ∃ m j, 0<m ∧ m<n ∧ Alcanza h p x m j

theorem sigueListo {n h p x : Nat} (a : Listo n h p x) (l : Nat) :
    Listo n (h+l) (p+peso l x) (iterar l x) := by
  obtain ⟨m,j,hm,ml,e,w,c⟩ := a
  refine ⟨m,j+l,hm,ml,?_⟩
  unfold Alcanza
  rw [Salidas.sumar,sumaPesos,e,Nat.add_sub_add_right,Nat.pow_add 2 j l,
      Nat.pow_add 2 h l]
  have v := Nat.mul_le_mul_right (2^l) c
  rw [Nat.mul_assoc 9] at v
  rw [Nat.mul_right_comm] at v
  exact ⟨rfl,by omega,v⟩

theorem daDirecta {n h : Nat} (a : Listo n h (peso h n+2) (iterar h n)) :
    Directa n h := by
  obtain ⟨m,j,hm,ml,e,w,c⟩ := a
  refine ⟨m,2^j*3^(peso h n+2-peso j m),j,?_,?_⟩
  · intro t
    have := Nat.mul_le_mul_right t c
    omega
  · intro t
    rw [Nat.mul_assoc (2^j), (alzar j m _).1,(alzarNueve h n t).1,e,
        ←Nat.mul_assoc (3^peso j m),←Nat.pow_add,Nat.add_sub_of_le w]

theorem pesoMaximo {i n : Nat} (h : peso i n=i) : 2^i ∣ n+1 := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [peso] at h
    have u := cantidad i (T n)
    have l : n%2=1 := by omega
    have a := ih (n:=T n) (by omega)
    have c : Nat.Coprime (2^(i+1)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
    apply c.dvd_of_dvd_mul_left
    rw [show 3*(n+1)=2*(T n+1) by unfold T; rw [if_neg (by omega)]; omega,Nat.pow_succ']
    exact Nat.mul_dvd_mul_left 2 a

theorem disponible {n k z : Nat} (hn : 5≤n) (hk : 8≤k) (hz : 2≤z)
    (x : iterar 16 n+1=2^k*z) :
    Listo n (16+k) (peso 16 n+2) (z-1) := by
  have c := Nat.pow_le_pow_right (n:=2) (by decide) hk
  have cz := Nat.mul_le_mul_right z c
  have pot := Nat.pow_add 2 16 k
  by_cases e : 2^16 ∣ n+1
  · obtain ⟨b,hb⟩ := e
    have l : 3^16*b=2^k*z := (unos hb).symm.trans x
    have g : Nat.Coprime (2^k) (3^16) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    obtain ⟨v,hv⟩ := g.dvd_of_dvd_mul_left (show 2^k ∣ 3^16*b from ⟨z,l⟩)
    have d : z=3^16*v := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k)
      rw [←l,hv]
      ac_rfl
    have v1 : 0<v := by omega
    have t := Nat.mul_le_mul_right v c
    have f : 2^16*v-1+1=2^16*v := by omega
    have q := unos f
    refine ⟨2^16*v-1,16,by omega,by omega,by omega,?_⟩
    rw [pesoUnos (show 2^16 ∣ n+1 from ⟨b,hb⟩),
        pesoUnos (show 2^16 ∣ 2^16*v-1+1 from ⟨v,f⟩),pot]
    constructor <;> omega
  · have u := conPar 15 n
    have g : 2^16*(iterar 16 n+1)≤3^15*(n+2) := u.resolve_left e
    have w : peso 16 n≤15 := by
      have := cantidad 16 n
      have f : peso 16 n≠16 := fun a => e (pesoMaximo a)
      omega
    have p := Nat.pow_le_pow_right (n:=3) (by decide) (Nat.add_le_add_right w 2)
    refine ⟨z-1,0,by omega,by omega,?_⟩
    unfold Alcanza
    rw [iterar, peso, Nat.sub_zero, Nat.pow_zero, Nat.one_mul]
    rw [pot]
    omega

#print axioms sigueListo
#print axioms daDirecta
#print axioms pesoMaximo
#print axioms disponible
end RamaImpar
