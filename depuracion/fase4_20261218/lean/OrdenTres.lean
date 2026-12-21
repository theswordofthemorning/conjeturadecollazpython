import ElevarRacha

/- El precio de elegir los últimos dígitos se puede contar sobre un
   período. Se demuestra la cobertura de los dos restos fijos módulo 8
   al levantar, y la diferencia exacta entre las dos elevaciones. -/
namespace OrdenTres
open ElevarRacha

theorem digito (a u : Nat) (h : 0<u) :
    a % (u*2) = a%u+u*(a/u%2) := by
  have p : a%u+u*(a/u%2)<u*2 := by
    have b:=Nat.mod_lt a h
    rcases Nat.mod_two_eq_zero_or_one (a/u) with c|c <;> rw [c] <;> simp <;> omega
  have r : a%u+u*(a/u%2)+(u*2)*(a/u/2)=a := by
    rw [Nat.add_assoc,Nat.mul_assoc u 2,←Nat.mul_add,Nat.mod_add_div,Nat.mod_add_div]
  calc
    _ = (a%u+u*(a/u%2)+(u*2)*(a/u/2))%(u*2) := by rw [r]
    _ = _ := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p]

theorem desplaza (a u : Nat) (h : 0<u) :
    (a+u) % (u*2) = a%u+u*((a/u+1)%2) := by
  rw [digito _ _ h,Nat.add_mod_right,Nat.add_div_right _ h]

theorem par (a z u : Nat) (h : 0<u) (r : a%u=z%u) :
    a%(u*2)=z%(u*2) ∨ (a+u)%(u*2)=z%(u*2) := by
  rw [digito _ _ h,desplaza _ _ h,digito z _ h,r]
  by_cases e : a/u%2=z/u%2
  · exact Or.inl (by rw [e])
  exact Or.inr (by rw [show (a/u+1)%2=z/u%2 by omega])

theorem mitad (n k : Nat) :
    3^(k+2^(n+1))%(2^(n+3)*2)=(3^k+2^(n+3))%(2^(n+3)*2) := by
  obtain ⟨t,e⟩:=potencia n
  have imp : (2*t+1)*3^k%2=1 := by
    rw [Nat.mul_mod,CimaCiclo.impar,show (2*t+1)%2=1 by omega]
  have u : (2*t+1)*3^k = 1+2*((2*t+1)*3^k/2) := by
    omega
  rw [Nat.pow_add,e,Nat.mul_comm (3^k),Nat.add_mul,Nat.one_mul,Nat.mul_assoc,u,
      Nat.mul_add (2^(n+3)),Nat.mul_one,←Nat.add_assoc,←Nat.mul_assoc,
      Nat.add_mul_mod_self_left]

theorem cubre (n z : Nat) (hz : z%8=1 ∨ z%8=3) :
    ∃ k<2^(n+1), 3^k%2^(n+3)=z%2^(n+3) := by
  induction n with
  | zero =>
    rcases hz with h|h
    · exact ⟨0,by decide,h.symm⟩
    exact ⟨1,by decide,h.symm⟩
  | succ n ih =>
    obtain ⟨k,b,c⟩:=ih
    rw [show 2^(n+1+3)=2^(n+3)*2 from Nat.pow_succ _ _,Nat.pow_succ 2 (n+1)]
    rcases par _ _ _ (Nat.pow_pos (by decide)) c with a|a
    · exact ⟨k,by omega,a⟩
    exact ⟨k+2^(n+1),by omega,(mitad n k).trans a⟩

theorem vuelta (n k : Nat) :
    3^(k+2^(n+1))%2^(n+3)=3^k%2^(n+3) := by
  obtain ⟨t,e⟩:=potencia n
  rw [Nat.pow_add,e,Nat.mul_comm (3^k),Nat.add_mul,Nat.one_mul,Nat.mul_assoc,
      Nat.add_mul_mod_self_left]

#print axioms digito
#print axioms mitad
#print axioms cubre
#print axioms vuelta
end OrdenTres
