import DosRachasCima

/- Levantar el exponente de 3 por un solo bit. La columna 5·2^k−1
   permite ganar n+1 pasos sobre k en infinitas fechas. -/
namespace ElevarRacha
open Salidas Reinicios BandasLibres DosRachasCima

theorem potencia (n : Nat) :
    ∃ t, 3^(2^(n+1))=1+2^(n+3)*(2*t+1) := by
  induction n with
  | zero => exact ⟨0,by decide⟩
  | succ n ih =>
    obtain ⟨t,e⟩:=ih
    let a:=2*t+1
    refine ⟨t+2^(n+1)*a*a,?_⟩
    have r : 2*(t+2^(n+1)*a*a)+1=a+2^(n+2)*a*a := by
      rw [show 2^(n+2)=2*2^(n+1) from Nat.pow_succ',Nat.mul_add 2 t]
      have := show 2*(2^(n+1)*a*a)=2*2^(n+1)*a*a by ac_rfl
      unfold a at *
      omega
    rw [Nat.pow_succ 2 (n+1),Nat.pow_mul,e,r]
    change (1+2^(n+3)*a)^2=1+2^(n+1+3)*(a+2^(n+2)*a*a)
    rw [Nat.pow_two,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul,
        show 2^(n+1+3)=2*2^(n+3) from Nat.pow_succ', Nat.mul_add (2*2^(n+3))]
    have z : 2^(n+3)*a*(2^(n+3)*a)=2*2^(n+3)*(2^(n+2)*a*a) := by
      rw [show 2^(n+3)=2*2^(n+2) from Nat.pow_succ']
      ac_rfl
    rw [z, Nat.mul_assoc 2 _ a]
    omega

theorem columna (n : Nat) :
    ∃ k, 0<k ∧ k<2^(n+1) ∧ ∃ q, 3^k*5+1=2^(n+3)*q := by
  induction n with
  | zero => exact ⟨1,by decide,by decide,2,by decide⟩
  | succ n ih =>
    obtain ⟨k,p,b,q,h⟩:=ih
    have z : 2^(n+1+1)=2^(n+1)*2 := Nat.pow_succ _ _
    have y : 2^(n+1+3)=2^(n+3)*2 := Nat.pow_succ _ _
    rcases Nat.mod_two_eq_zero_or_one q with a|a
    · refine ⟨k,p,by omega,q/2,?_⟩
      rw [y,Nat.mul_assoc,h,show 2*(q/2)=q by omega]
    obtain ⟨t,j⟩:=potencia n
    let u:=(2*t+1)*(3^k*5)
    have g : 3^k%2=1 := CimaCiclo.impar k
    have l : u%2=1 := by
      unfold u
      rw [Nat.mul_mod,Nat.mul_mod (3^k),g,show (2*t+1)%2=1 by omega]
    refine ⟨k+2^(n+1),by omega,by omega,(q+u)/2,?_⟩
    rw [y, Nat.mul_assoc, show 2*((q+u)/2)=q+u by omega,
        Nat.pow_add,j,Nat.mul_add (2^(n+3)) q u,←h, Nat.mul_add (3^k),Nat.mul_one,Nat.add_mul (3^k)]
    have e : 3^k*(2^(n+3)*(2*t+1))*5=2^(n+3)*u := by unfold u; ac_rfl
    rw [e]
    omega

theorem prueba {x k m a q s : Nat} (hx : 1<x) (hk : 0<k) (r : k+m=s+2)
    (h : x+1=2^k*a) (c : 3^k*a+1=2^(m+1)*q) :
    (∃ y, 1<y ∧ y≤x ∧ ¬CimaCiclo.visita y (s+1)) ∧
    (∃ y j, 1<y ∧ y≤x ∧ s<j ∧ 2^j<3^peso j y ∧
      ∀ b, libre j (peso j y) b y (iterar j y)) := by
  obtain ⟨u,v⟩:=ventajas hk r h c
  have z:=Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right (x+1) (Nat.pow_le_pow_left (by decide : 2≤3) s)) u)
  have p : 2<iterar (k+m+1) x := by omega
  exact ⟨fisico p (by omega : 0<x) u (Nat.le_refl _),
    precio p (by omega : 0<x) u (Nat.le_refl _) v⟩

theorem familia (n : Nat) :
    ∃ k, 0<k ∧ k<2^(n+1) ∧
      (∃ y, 1<y ∧ y<5*2^k ∧ ¬CimaCiclo.visita y (k+n+1)) ∧
      (∃ y j, 1<y ∧ y<5*2^k ∧ k+n<j ∧ 2^j<3^peso j y ∧
         ∀ b, libre j (peso j y) b y (iterar j y)) := by
  obtain ⟨k,p,r,q,h⟩:=columna n
  have u:=Nat.pow_pos (n:=k) (by decide : 0<2)
  have g : 2^k*5-1+1=2^k*5 := by omega
  obtain ⟨⟨a,i,v,c⟩,b,j,s,t,d,e,f⟩:=prueba (by omega : 1<2^k*5-1) p
    (by omega : k+(n+2)=k+n+2) g h
  exact ⟨k,p,r,⟨a,i,by omega,c⟩,b,j,s,by omega,d,e,f⟩

#print axioms potencia
#print axioms columna
#print axioms prueba
#print axioms familia
end ElevarRacha
