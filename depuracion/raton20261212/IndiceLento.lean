/- Cota hacia atrás de la distancia hasta el múltiplo superior. -/
import IndiceRapido
namespace FijoP
open SeparacionP PruebaM Salidas TresUnos SieteRelojes

theorem distancia {k x n : Nat} (he : iterar k x+1=3^(peso k x)*n) :
    2^k*n≤x+2^(k-peso k x) := by
  induction k generalizing x n with
  | zero => simpa [iterar,peso] using Nat.le_of_eq he.symm
  | succ k ih =>
    rw [iterar,peso,Nat.pow_add,Nat.mul_assoc] at he
    have ht := ih he
    rw [peso,Nat.pow_succ',Nat.mul_assoc]
    have hp := Dirigir.peso_le k (T x)
    by_cases hh : x%2=0
    · rw [hh,Nat.pow_zero,Nat.one_mul] at ht
      rw [hh,Nat.add_zero (peso k (T x)),show k+1-peso k (T x)=k-peso k (T x)+1 by omega,Nat.pow_succ']
      have hv : 2*T x=x := by unfold T; rw [if_pos hh]; omega
      omega
    have hm : x%2=1 := by omega
    rw [hm,Nat.pow_one,Nat.mul_left_comm] at ht
    rw [hm,show k+1-(peso k (T x)+1)=k-peso k (T x) by omega]
    have hv : 2*T x=3*x+1 := by unfold T; rw [if_neg hh]; omega
    have := Nat.two_pow_pos (k-peso k (T x))
    omega

theorem menos_uno {k x n : Nat} (he : x+1=2^k*n) :
    iterar k x+1=3^k*n ∧ peso k x=k := by
  induction k generalizing x n with
  | zero => simpa [iterar,peso] using he
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at he
    have ht : x%2=1 := by omega
    have hf : T x+1=2^k*(3*n) := by
      rw [Nat.mul_left_comm]
      unfold T
      rw [if_neg (by omega)]
      omega
    have h := ih hf
    rw [iterar,peso,ht,Nat.pow_succ,Nat.mul_assoc,h.2]
    exact ⟨h.1,rfl⟩

theorem menos_tres {k x n : Nat} (hk : 3≤k) (he : x+3=2^k*n) :
    iterar k x+1=3^(k-2)*n ∧ peso k x=k-2 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add,Nat.mul_assoc,show 2^3=8 by decide] at he
  have h : iterar 3 x+1=2^l*(3*n) ∧ peso 3 x=1 := by
    rw [Nat.mul_left_comm]
    simp only [iterar,peso,T]
    split <;> split <;> split <;> omega
  have hn := menos_uno h.1
  rw [sumar,InicioTernario.peso_suma,hn.1,hn.2,h.2,show 3+l-2=l+1 by omega,
    Nat.pow_succ,Nat.mul_assoc]
  exact ⟨rfl,by omega⟩

#print axioms distancia
#print axioms menos_tres


theorem obstaculo {g k w : Nat} (hg : 1≤g) (hk : 3≤k)
    (hw : w%2^k=2^k-3 ∨ w%2^k=2^k-5) :
    ¬ Alineado k 2 1 0 g w := by
  let n := w/2^k+1
  have ht : 8≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have hz := Nat.mod_add_div w (2^k)
  have ha : (w+3=2^k*n ∨ w+5=2^k*n) := by
    unfold n
    rw [Nat.mul_succ]
    omega
  have hp : (iterar k (2+w)+1=3^(peso k (2+w))*n) ∧
      ((peso k (2+w)=k ∧ w+3=2^k*n) ∨ (peso k (2+w)=k-2 ∧ w+5=2^k*n)) := by
    rcases ha with h|h
    · obtain ⟨he,hu⟩ := menos_uno (show 2+w+1=2^k*n by omega)
      exact ⟨by rw [hu,he],Or.inl ⟨hu,h⟩⟩
    obtain ⟨he,hu⟩ := menos_tres hk (show 2+w+3=2^k*n by omega)
    exact ⟨by rw [hu,he],Or.inr ⟨hu,h⟩⟩
  intro hh
  simp only [Alineado,Nat.pow_zero,Nat.one_mul,Nat.add_zero] at hh
  obtain ⟨he,hu⟩ := hh
  obtain ⟨he',hu'⟩ := hp
  rw [hu,Nat.pow_add,Nat.mul_assoc,he] at he'
  have hd := distancia he'
  rw [Nat.mul_left_comm (2^k) (3^g)] at hd
  have hs : 2^g≤3^g := Nat.pow_le_pow_left (by decide) _
  have hl : 3≤3^g := Nat.pow_le_pow_right (by decide : 0<3) hg
  rcases hu' with ⟨hc,hf⟩|⟨hc,hf⟩
  · rw [←hf,Nat.mul_add,show k-peso k (1+3^g*w)=g by omega] at hd
    omega
  rw [←hf,Nat.mul_add,show k-peso k (1+3^g*w)=g+2 by omega,Nat.pow_add,show 2^2=4 by decide] at hd
  omega

#print axioms obstaculo
end FijoP
