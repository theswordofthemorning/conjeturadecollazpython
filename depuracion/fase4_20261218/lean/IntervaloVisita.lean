import FranjaPalabras

/- Ventana en enteros para un visitante de peso acotado, sin limitar
   previamente el reloj. Basta un testigo sin vueltas ni sitios bajos. -/
namespace IntervaloVisita
open Salidas Reinicios

def prod (a : List Nat) (c : Nat) := (a.map (fun u => 3*u+c)).prod

theorem sacar {a : List Nat} {u : Nat} (c : Nat) (hu : u∈a) :
    prod a c = (3*u+c)*prod (a.erase u) c := by
  induction a with
  | nil => simp at hu
  | cons x a ih =>
    by_cases e : x=u
    · subst x
      simp [prod]
    have f := ih ((List.mem_cons.mp hu).resolve_left (Ne.symm e))
    simp only [prod] at f
    simp [prod,e,f,Nat.mul_left_comm]

theorem positivo {a : List Nat} (h : ∀ u∈a, 0<u) : 0<prod a 0 := by
  induction a with
  | nil => simp [prod]
  | cons x a ih =>
    have f:=ih (fun u hu => h u (by simp [hu]))
    change 0<(3*x+0)*prod a 0
    rw [Nat.add_zero]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (h x (by simp))) f

theorem grande {a : List Nat} {y p : Nat} (ha : a.Nodup) (hp : a.length=p+1)
    (h : ∀ u∈a, y≤u) : ∃ u∈a, 3*y+p≤3*u := by
  apply Classical.byContradiction
  intro b
  have d : ∀ u∈a, (u-y)∈List.range p := by
    intro u hu
    have e : ¬3*y+p≤3*u := fun e=> b ⟨u,hu,e⟩
    have := h u hu
    rw [List.mem_range]
    omega
  have t:=FranjaPalabras.inyectar a _ _ ha d (by
    intro x hx v hv g
    have r:=h x hx
    have s:=h v hv
    omega)
  rw [List.length_range] at t
  omega

theorem telescopio {a : List Nat} {y : Nat} (ha : a.Nodup)
    (h : ∀ u∈a, y≤u) : 3*y*prod a 1 ≤ (3*y+a.length)*prod a 0 := by
  suffices v : ∀ p (b : List Nat), b.Nodup → b.length=p → (∀ u∈b, y≤u) →
      3*y*prod b 1 ≤ (3*y+p)*prod b 0 from v _ _ ha rfl h
  intro p
  induction p with
  | zero =>
    intro b _ e _
    simp [List.length_eq_zero_iff.mp e,prod]
  | succ p ih =>
    intro b hb e l
    obtain ⟨u,hu,r⟩:=grande hb e l
    have s:=ih (b.erase u) (List.Nodup.erase _ hb)
      (by rw [List.length_erase_of_mem hu,e,Nat.add_sub_cancel])
      (fun v hv=>l v (List.mem_of_mem_erase hv))
    have f : (3*y+p)*(3*u+1) ≤ (3*y+(p+1))*(3*u) := by
      rw [←Nat.add_assoc,Nat.add_mul (3*y+p) 1 (3*u),Nat.mul_add (3*y+p),Nat.mul_one,Nat.one_mul]
      omega
    rw [sacar 1 hu,sacar 0 hu,Nat.add_zero,Nat.mul_left_comm]
    refine Nat.le_trans (Nat.mul_le_mul_left _ s) ?_
    rw [←Nat.mul_assoc, Nat.mul_comm (3*u+1),←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ f

def impares : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,y => if y%2=0 then impares n (T y) else y::impares n (T y)

theorem largo (n y : Nat) : (impares n y).length=peso n y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [impares,peso]
    split
    · rw [ih]; omega
    rw [List.length_cons,ih]
    omega

theorem producto (n y : Nat) :
    2^n*iterar n y*prod (impares n y) 0 =
    3^peso n y*y*prod (impares n y) 1 := by
  induction n generalizing y with
  | zero => simp [iterar,peso,impares,prod]
  | succ n ih =>
    have e:=ih (T y)
    rw [Nat.pow_succ',iterar,peso,Nat.pow_add,impares]
    split
    next h =>
      have a : 2*T y=y := by simp [T,h]; omega
      rw [h,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc 2,Nat.mul_assoc 2,e]
      conv => rhs; arg 1; arg 2; rw [←a]
      ac_rfl
    next h =>
      have a : 2*T y=3*y+1 := by simp [T,h]; omega
      rw [show y%2=1 by omega,Nat.pow_one]
      change _ * ((3*y+0)*prod _ 0) = _ * ((3*y+1)*prod _ 1)
      rw [Nat.add_zero]
      refine Eq.trans (b:=2*(2^n*iterar n (T y)*prod (impares n (T y)) 0)*(3*y)) (by ac_rfl) ?_
      rw [e,←a]
      ac_rfl

theorem sitio {n y u : Nat} (h : u∈impares n y) :
    ∃ i<n, iterar i y=u := by
  induction n generalizing y with
  | zero => simp [impares] at h
  | succ n ih =>
    rw [impares] at h
    have w : u=y ∨ u∈impares n (T y) := by
      split at h
      · exact Or.inr h
      exact List.mem_cons.mp h
    rcases w with rfl|w
    · exact ⟨0,Nat.zero_lt_succ _,rfl⟩
    obtain ⟨i,hi,e⟩:=ih w
    exact ⟨i+1,by omega,e⟩

theorem sin_duplicar {n y : Nat}
    (u : ∀ i<n, ∀ j<n, i<j → iterar i y ≠ iterar j y) :
    (impares n y).Nodup := by
  induction n generalizing y with
  | zero => simp [impares]
  | succ n ih =>
    have b:=ih (y:=T y) (fun i hi j hj h =>
      u (i+1) (by omega) (j+1) (by omega) (by omega))
    rw [impares]
    split
    · exact b
    refine List.nodup_cons.mpr ⟨fun h => ?_,b⟩
    obtain ⟨i,hi,e⟩:=sitio h
    exact u 0 (by omega) (i+1) (by omega) (by omega) e.symm

theorem suma (a b y : Nat) :
    peso (a+b) y = peso a y+peso b (iterar a y) := by
  induction a generalizing y with
  | zero => simp [peso,iterar]
  | succ a ih =>
    rw [Nat.succ_add,peso,ih,peso,iterar,Nat.add_assoc]

theorem sigue (i y : Nat) (h : 0<y) : 0<iterar i y := by
  induction i generalizing y with
  | zero => exact h
  | succ i ih =>
    apply ih
    unfold T
    split <;> omega

def llega (x z p n y : Nat) :=
  0<y ∧ y<x ∧ iterar n y=z ∧ peso n y≤p

def breve (x z p n : Nat) :=
  ∀ i<n, ∀ v, ¬llega x z p i v

variable {x z p n y : Nat}

theorem elegir (c : llega x z p n y) :
    ∃ l≤n, ∃ u, llega x z p l u ∧ breve x z p l := by
  induction n using Nat.strongRecOn generalizing y with
  | ind n ih =>
    by_cases e : breve x z p n
    · exact ⟨n, Nat.le_refl _, y,c,e⟩
    unfold breve at e
    simp only [Classical.not_forall,Classical.not_not] at e
    obtain ⟨i,h,v,g⟩:=e
    obtain ⟨l,r,b⟩:=ih i h g
    exact ⟨l,by omega,b⟩

theorem altura (c : llega x z p n y) (b : breve x z p n) :
    ∀ i≤n, 0<i → x≤iterar i y := by
  intro i hi e
  obtain ⟨hy,_,h,w⟩:=c
  rw [←Nat.add_sub_of_le hi,sumar] at h
  rw [←Nat.add_sub_of_le hi,suma] at w
  exact Nat.le_of_not_gt (fun a =>
    b (n-i) (by omega) _ ⟨sigue _ _ hy,a,h,by omega⟩)

theorem distintos (c : llega x z p n y) (b : breve x z p n) :
    ∀ i<n, ∀ j<n, i<j → iterar i y ≠ iterar j y := by
  intro i hi j hj ij e
  obtain ⟨hy,hyx,h,w⟩:=c
  have a : peso i y≤peso j y := by
    have d:=suma i (j-i) y
    rw [Nat.add_sub_of_le (by omega : i≤j)] at d
    omega
  have g := Nat.le_of_lt hj
  rw [←Nat.add_sub_of_le g,sumar,←e] at h
  rw [←Nat.add_sub_of_le g,suma,←e] at w
  apply b (i+(n-j)) (by omega) y
  exact ⟨hy,hyx,by rw [sumar]; exact h,by rw [suma]; omega⟩

theorem techo (c : llega x z p n y) (b : breve x z p n) :
    3*(2^n*z) ≤ 3^peso n y*(3*y+peso n y) := by
  have a : ∀ u∈impares n y, y≤u := by
    intro u hu
    obtain ⟨i,hi,rfl⟩:=sitio hu
    cases i with
    | zero => exact Nat.le_refl _
    | succ i =>
      exact Nat.le_trans (Nat.le_of_lt c.2.1) (altura c b _ (by omega) (by omega))
  have h:=positivo (a:=impares n y) (fun u hu=>Nat.lt_of_lt_of_le c.1 (a u hu))
  have t:=telescopio (sin_duplicar (distintos c b)) a
  rw [largo] at t
  apply Nat.le_of_mul_le_mul_right _ h
  rw [←c.2.2.1,Nat.mul_assoc 3,producto]
  refine Nat.le_trans (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left (3^peso n y) t)) ?_
  · ac_rfl
  exact Nat.le_of_eq (by ac_rfl)

theorem base (c : llega x z p n y) (b : breve x z p n) (hz : x≤z) :
    y%2=1 ∧ 2*x ≤ 3*y+1 ∧ (3*y+1)*3^peso n y ≤ 3*(2^n*z) := by
  cases n with
  | zero =>
    have h:=c.2.2.1
    rw [iterar] at h
    have := c.2.1
    omega
  | succ n =>
    have a : x≤T y:=altura c b 1 (by omega) (by decide)
    have e : y%2=1 := by have :=c.2.1; unfold T at a; split at a <;> omega
    have u : 3*y+1=2*T y:=by unfold T; split <;> omega
    refine ⟨e,by omega,?_⟩
    rw [←c.2.2.1,iterar,peso,e,Nat.pow_succ',Nat.pow_add,Nat.pow_one,u]
    have t:=Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 2 (GiroMinimo.piso n (T y)))
    rw [Nat.mul_assoc 2 (2^n)]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) t

theorem ventana (c : llega x z p n y) (hz : x≤z) :
    ∃ l≤n, ∃ u, llega x z p l u ∧ u%2=1 ∧ 2*x≤3*u+1 ∧
      (3*u+1)*3^peso l u ≤ 3*(2^l*z) ∧
      3*(2^l*z) ≤ 3^peso l u*(3*u+peso l u) := by
  obtain ⟨l,hl,u,d,b⟩:=elegir c
  obtain ⟨a,f,g⟩:=base d b hz
  exact ⟨l,hl,u,d,a,f,g,techo d b⟩


theorem grosero (l u : Nat) : 2^l*iterar l u ≤ 4^peso l u*u := by
  induction l generalizing u with
  | zero => simp [iterar,peso]
  | succ l ih =>
    have a : 2*T u ≤ 4^(u%2)*u := by
      rcases Nat.mod_two_eq_zero_or_one u with e|e
      · simp [T,e]; omega
      simp [T,e]; omega
    rw [Nat.pow_succ',iterar,Nat.mul_assoc,peso,Nat.pow_add]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (ih (T u))) ?_
    rw [Nat.mul_left_comm, Nat.mul_comm (4^(u%2)),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ a

theorem reloj (c : llega x z p n y) (hz : x≤z) : n<2*peso n y := by
  have e:=grosero n y
  rw [c.2.2.1,show 4=(2:Nat)^2 by decide, ←Nat.pow_mul] at e
  apply Nat.lt_of_not_ge
  intro h
  have r:=Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) h) hz
  exact Nat.not_lt_of_ge (Nat.le_trans r e)
    (Nat.mul_lt_mul_of_pos_left c.2.1 (Nat.pow_pos (by decide)))

#print axioms producto
#print axioms telescopio
#print axioms ventana
#print axioms reloj
end IntervaloVisita
