/- Primer plazo posible de una entrada directa en el conjunto 3^r ∣ k.
   No se fija el valor del parámetro t=k/3^r. -/
import VueltaEntrada

namespace EntradaDirecta
open Salidas TresUnos

theorem pequeno {r : Nat} (h : r≤7) : 4^r<9*3^r := by
  induction r with
  | zero => decide
  | succ r _ =>
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem inicial {r : Nat} (h : r≤7) : Entrada r (2*r) := by
  let t := 2*7^r
  have p : 0<t := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have e : 4^r*t%9=2 := by
    unfold t
    rw [Nat.mul_left_comm,← Nat.mul_pow,Nat.mul_mod,Nat.pow_mod]
    change (2%9*(1^r%9))%9=2
    simp
  let l := 4^r*t/9
  have f : l<3^r*t := by
    have a := Nat.mul_lt_mul_of_pos_right (pequeno h) p
    rw [Nat.mul_assoc] at a
    unfold l; omega
  refine ⟨t,81*l+20,⟨l,f,Or.inr rfl⟩,?_⟩
  have a : 81*l+20=2+2^(2*r)*(9*t) := by
    rw [Nat.mul_left_comm (2^(2*r)) 9,Nat.pow_mul]
    change 81*l+20=2+9*(4^r*t)
    unfold l; omega
  have b := EntradaOchenta.ciclos (a:=2) (Or.inr rfl) r
  rw [a,trasladar,b.1,b.2,Nat.mul_left_comm (3^r),Nat.add_comm 2]

theorem borde {r : Nat} (h : r≤7) : Entrada r (2*r) ∧ ∀ j, Entrada r j → 2*r≤j := by
  refine ⟨inicial h,?_⟩
  intro j c
  rcases necesario c with a | ⟨i,d,e,⟨b,p,g,w⟩,_⟩
  · exact a.2
  have a := techo d b
  rw [g,w,Nat.add_comm r,Nat.pow_add 3 2,Nat.mul_assoc] at a
  have z := Nat.mul_le_mul_left (3^r) (show 2≤b+1 by omega)
  rw [Nat.mul_comm (3^r) 2] at z
  have u := pequeno h
  have l : 2^(2*r)<2^(d+1) := by
    rw [Nat.pow_mul,Nat.pow_succ' (n:=d)]
    change 4^r<2*2^d
    omega
  by_cases t : 2*r≤j
  · exact t
  · have := Nat.pow_le_pow_right (by decide : 0<2) (show d+1≤2*r by omega)
    omega

theorem preciso {r D : Nat} (h : 8≤r) (f : Regreso (r+2) D)
    (minimo : ∀ d, Regreso (r+2) d → D≤d) (j : Nat) :
    Entrada r j ↔ D≤j ∧ 2^j<3^(j-D+r+4) := by
  rw [exacto h]
  constructor
  · rintro ⟨i,d,z,b,u⟩
    have := minimo d b
    refine ⟨by omega,Nat.lt_of_lt_of_le u ?_⟩
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rintro ⟨e,p⟩
    exact ⟨j-D,D,by omega,f,p⟩

theorem recortar {r i d : Nat} (a : 6≤i) (c : 2^(i+d)<3^(i+r+4)) (p : Regreso (r+2) d) :
    ∃ t l v, l<3^r*t ∧ iterar (i+d) (81*l+20)=9*(3^r*t)+2 ∧
      iterar i (9*l+2)=v ∧ 0<v ∧ 12*(v+1)≤9*(3^r*t)+2 := by
  obtain ⟨b,_,e,w⟩ := p
  obtain ⟨v,l,t,g,u,z⟩ := elegir i d b (27*(3^r*(b+1))+64*2^d)
  have h : 27*(3^r*(b+1))<v := by omega
  refine ⟨t,l,v,grande c u z h,regreso e w u z,?_,by omega,?_⟩
  · rw [show i=1+(i-1) by omega,Nat.pow_add,Nat.mul_assoc] at u
    rw [show i=1+(i-1) by omega,sumar,show iterar 1 (9*l+2)=2^(i-1)*v from paso _ (by omega),
      Copa.dobles]
  · have bnd := (balance (r:=r) u z).1
    have s := Nat.mul_le_mul_right v (show 2^(i+d)+1≤3^(i+r+4) by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm i d,Nat.pow_add 2 d,Nat.mul_assoc] at s
    have t' := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0<2) a)
    have y := Nat.mul_le_mul_left (2^d) t'
    rw [Nat.mul_left_comm (2^d) (2^6)] at y
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=d) (by decide : 0<2))
    rw [Nat.mul_left_comm (2^d) 12,Nat.mul_add (2^d),Nat.mul_one,Nat.mul_add (2^d),
        Nat.mul_left_comm (2^d) 9,Nat.mul_comm (2^d) 2]
    omega

#print axioms inicial
#print axioms borde
#print axioms preciso
#print axioms recortar
end EntradaDirecta
