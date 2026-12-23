import CodexBMasAllaDeLosPatrones

/- Codex B · Quitar los últimos p impares en un contacto situado
   estrictamente por encima de 3^p c. El resto positivo obliga a
   un bloque de longitud grande en la derecha y a una órbita corta
   en la izquierda. -/
namespace CodexBPorEncimaDeLaCima
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBCuatroViajeros (origen)
attribute [local irreducible] T iterar peso
variable {i j d p z y n k m a b v c e r : ℕ}
set_option maxHeartbeats 2500000

theorem separa (h : p≤peso n y) :
    ∃ d k, d+k=n ∧ peso k (iterar d y)=p ∧ peso d y+p=peso n y := by
  induction n generalizing y with
  | zero =>
    rw [peso] at h
    exact ⟨0,0,rfl,by rw [peso];omega,by omega⟩
  | succ n ih =>
    rw [peso] at h
    by_cases l : p≤peso n (T y)
    · obtain ⟨d,k,u,t,f⟩ := ih l
      exact ⟨d+1,k,by omega,by rw [iterar,t],by rw [peso,peso];omega⟩
    exact ⟨0,n+1,by omega,by rw [iterar,peso];omega,by rw [peso,peso];omega⟩

theorem retira (f : iterar n y=a+3^peso n y*c) :
    ∃ z, y=z+2^n*c ∧ peso n y=peso n z ∧ iterar n z=a := by
  have l : 2^n*c≤y := by
    by_contra! v
    have := ImparesSocio.compacto v
    omega
  obtain ⟨z,g⟩ := Nat.exists_eq_add_of_le l
  rw [add_comm] at g
  have p := alzar n z c
  rw [←g] at p
  rw [p.2] at f
  exact ⟨z,g,p.2,by omega⟩

theorem residuo (f : iterar k y=a+3^peso k y*c) (u : 0<a) :
    ∃ z, y=z+2^k*c ∧ 0<z ∧ 3^peso k y*z≤2^k*a := by
  obtain ⟨z,g,t,l⟩ := retira f
  have p : 0<z := by
    by_contra! r
    have e (k : ℕ) : iterar k 0=0 := by
      induction k with
      | zero => rw [iterar]
      | succ k ih => rw [iterar,show T 0=0 by decide +kernel,ih]
    rw [show z=0 by omega,e] at l
    omega
  exact ⟨z,g,p,by rw [t,←l];exact BasesPadres.cota _ _⟩

theorem ancho (t : 7≤m) : 5*2^m<3^(m-1) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le t
  rw [show 7+u-1=6+u by omega,pow_add,pow_add,←mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le (by decide : 5*2^7<3^6)
    (Nat.pow_le_pow_left (by decide) u) (by positivity)

theorem corto (t : 7≤m) (q : y<2^m*c) (l : peso n y≤p)
    (f : iterar n y=a+3^p*c) (u : 0<a) (h : 3^(m-1)*a≤3^p) : False := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,mul_assoc] at f
  obtain ⟨z,g,r,d⟩ := residuo f u
  have j := Nat.lt_of_mul_lt_mul_right (show 2^n*3^b*c<2^m*c by rw [mul_assoc];omega)
  have e₁ : 3^peso n y * 3^(m-1) ≤ 3^peso n y * (2^n*3^b) := by
    rw [←mul_assoc,mul_comm (3^peso n y) (2^n),mul_assoc,←pow_add 3 (peso n y) b]
    calc
      _ ≤ (3^peso n y*z)*3^(m-1) := Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_right _ r)
      _ ≤ 2^n*a*3^(m-1) := Nat.mul_le_mul_right _ d
      _ = 2^n*(3^(m-1)*a) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  have := Nat.le_of_mul_le_mul_left e₁ (show 0<3^peso n y by positivity)
  have := ancho t
  omega

theorem crece (t : 7≤m) (l : 0<z) (f : 3^p*z≤2^k*a)
    (h : 3^(m-1)*a≤3^p) : m≤k ∧ 5<2^(k-m) ∧ z≤2^(k-m) := by
  have e : 3^(m-1)*z≤2^k := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0<3^p)
    calc
      _ = 3^(m-1)*(3^p*z) := by ring
      _ ≤ 3^(m-1)*(2^k*a) := Nat.mul_le_mul_left _ f
      _ = 2^k*(3^(m-1)*a) := by ring
      _ ≤ _ := by rw [mul_comm (3^p)];exact Nat.mul_le_mul_left _ h
  have s := ancho t
  have j := (Nat.le_mul_of_pos_right _ l).trans e
  have w : m≤k := by
    by_contra! g
    have := Nat.pow_le_pow_right (by decide : 0<2) g.le
    omega
  rw [show (2:ℕ)^k=2^m*2^(k-m) by rw [←pow_add,Nat.add_sub_of_le w]] at e j
  have q := Nat.lt_of_mul_lt_mul_left (show 2^m*5<2^m*2^(k-m) by rw [mul_comm _ 5];omega)
  exact ⟨w,q,Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right z
    (by omega : 2^m≤3^(m-1))).trans e) (by positivity)⟩

end CodexBPorEncimaDeLaCima
#print axioms CodexBPorEncimaDeLaCima.separa
#print axioms CodexBPorEncimaDeLaCima.retira
#print axioms CodexBPorEncimaDeLaCima.corto
#print axioms CodexBPorEncimaDeLaCima.crece
