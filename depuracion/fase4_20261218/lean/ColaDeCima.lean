import DosRachasCima

/- Una racha impar seguida por una palabra de paridad cualquiera.
   Sólo se cobra el número de pares, independientemente de sus posiciones. -/
namespace ColaDeCima
open Salidas Reinicios MinimoCima DosRachasCima BandasLibres

theorem margen (n x h : Nat) (cuenta : peso n x+h=n) :
    2^n*(iterar n x+1) ≤ 3^peso n x*(x+2^h) := by
  induction n generalizing x h with
  | zero => simp [peso] at cuenta; simp [iterar,peso,cuenta]
  | succ n ih =>
    rw [peso] at cuenta
    have b : peso n (T x) ≤ n := by
      suffices ∀ d y,peso d y≤d from this n (T x)
      intro d y
      induction d generalizing y with
      | zero => simp [peso]
      | succ d hi => rw [peso]; have := hi (T y); omega
    let u:=n-peso n (T x)
    have r : peso n (T x)+u=n:=by unfold u; omega
    have t : 2*(T x+2^u)≤3^(x%2)*(x+2^h) := by
      have pv : 0<2^u:=Nat.pow_pos (by decide)
      rcases Nat.mod_two_eq_zero_or_one x with c|c
      · rw [show h=u+1 by omega,Nat.pow_succ']
        simp [T,c]
        omega
      rw [show h=u by omega]
      simp [T,c]
      omega
    conv => lhs; rw [Nat.pow_succ',Nat.mul_assoc 2]
    rw [peso,iterar,Nat.pow_add,
        Nat.mul_comm (3^(x%2)),Nat.mul_assoc (3^peso n (T x))]
    have z:=Nat.mul_le_mul_left 2 (ih (T x) u r)
    rw [Nat.mul_left_comm 2 (3^peso n (T x))] at z
    exact Nat.le_trans z (Nat.mul_le_mul_left _ t)

theorem suficiente (k n : Nat) (p : 0<k) (h : 2*n≤k) : 2^(k+n)<3^k := by
  have u : 2^(k+n)*2^(k+n)≤8^k := by
    rw [←Nat.pow_add,show 8=2^3 by decide,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have v : 8^k<9^k:=Nat.pow_lt_pow_left (by decide) (by omega)
  rw [show 9=3*3 by decide,Nat.mul_pow] at v
  exact Nat.lt_of_not_ge fun e => Nat.not_le_of_gt (Nat.lt_of_le_of_lt u v) (Nat.mul_le_mul e e)

theorem precio_corto {k n x a u : Nat} (h : x+1=2^k*a) (l : 2^(k+u)<3^k)
    (c : peso n (iterar k x)+u=n) :
    num x (k+n)<den x (k+n)*(x+2) := by
  have f:=repetir vuelta1 k x a h
  rw [Nat.one_mul] at f
  have r : 2^k*(iterar k x+2^u)<3^k*(x+2) := by
    have p : 2^k*(iterar k x+1)=3^k*(x+1) := by rw [f,h]; ac_rfl
    rw [show x+2=x+1+1 by omega,Nat.mul_add (3^k) _ 1,Nat.mul_one,←p]
    rw [Nat.pow_add] at l
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right _ _) _) (Nat.add_lt_add_left l _)
  unfold num den
  rw [sumar,IntervaloVisita.suma,peso_unos h,Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2^k) (margen n (iterar k x) u c)) ?_
  rw [Nat.mul_left_comm,Nat.mul_comm (3^k),Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left r (Nat.pow_pos (by decide))

theorem gana {s j x : Nat} (h : 2^j*3^s<3^peso j x*2^s) :
    3^s*(x+1)<2^s*(iterar j x+1) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
  rw [←Nat.mul_assoc,Nat.mul_left_comm (2^j) (2^s)]
  have a:=Nat.mul_lt_mul_of_pos_right h (show 0<x+1 by omega)
  rw [Nat.mul_comm (3^peso j x),Nat.mul_assoc (2^s)] at a
  exact Nat.lt_of_lt_of_le a (Nat.mul_le_mul_left _ (piso _ _))

theorem dos_minimos {k n a x s u : Nat} (hx : 1<x) (h : x+1=2^k*a) (p : 0<k)
    (l : 2*u≤k) (c : peso n (iterar k x)+u=n) (v : 2^(k+n)*3^s<3^(k+peso n (iterar k x))*2^s) :
    (∃ y, 1<y ∧ y≤x ∧ ¬CimaCiclo.visita y (s+1)) ∧
    (∃ y j, 1<y ∧ y≤x ∧ s<j ∧ 2^j<3^peso j y ∧
         ∀ b, libre j (peso j y) b y (iterar j y)) := by
  have y : peso (k+n) x=k+peso n (iterar k x) := by
    rw [IntervaloVisita.suma,peso_unos h]
  rw [←y] at v
  have t:=gana v
  have r:=Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right (x+1) (Nat.pow_le_pow_left (by decide : 2≤3) s)) t)
  have b : 2<iterar (k+n) x := by omega
  exact ⟨fisico b (by omega : 0<x) t (Nat.le_refl _),
    precio b (by omega : 0<x) t (Nat.le_refl _) (precio_corto h (suficiente k u p l) c)⟩

#print axioms margen
#print axioms suficiente
#print axioms precio_corto
#print axioms gana
#print axioms dos_minimos
end ColaDeCima
