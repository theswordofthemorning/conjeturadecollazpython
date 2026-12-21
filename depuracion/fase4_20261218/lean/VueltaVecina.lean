import Reinicios

/- El primer encuentro de x con x-1 puede haberse perdido al salir de
   la tabla del vecino. Se trata del atajo y del mismo reloj en ambos.
   La afirmación sobre la primera fecha se refiere sólo a esa pareja. -/
namespace VueltaVecina
open Salidas Reinicios

theorem primera {n x y : Nat} (h : iterar n x ≠ iterar n y) :
    ∀ i ≤ n, iterar i x ≠ iterar i y := by
  intro i hi e
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [sumar, sumar, e] at h
  exact h rfl

theorem salida (a : Nat) :
    let x := 30338 + 2^16*(3*a)
    let y := 10112 + 2^16*a
    iterar 16 x = 38 + 243*a ∧ iterar 16 y = 38 + 243*a ∧
      iterar 15 x ≠ iterar 15 y := by
  have h : iterar 16 30338 = 38 ∧ iterar 16 10112 = 38 ∧
      peso 16 30338 = 4 ∧ peso 16 10112 = 5 ∧
      iterar 15 30338 = 25 ∧ iterar 15 10112 = 76 ∧
      peso 15 30338 = 3 ∧ peso 15 10112 = 5 := by decide +kernel
  obtain ⟨hx,hy,px,py,ix,iy,qx,qy⟩ := h
  dsimp only
  rw [(alzar 16 30338 _).1,(alzar 16 10112 _).1,hx,hy,px,py]
  refine ⟨by omega, by omega, ?_⟩
  rw [show 2^16*(3*a) = 2^15*(6*a) by omega, show 2^16*a = 2^15*(2*a) by omega,
    (alzar 15 30338 _).1,(alzar 15 10112 _).1,ix,iy,qx,qy]
  omega

theorem racha {x u k a : Nat}
    (h : x+1 = 2^(k+1)*u) (v : 3^k*u = 10113 + 2^16*a) :
    0 < x-1 ∧ x-1 < x ∧
    iterar (k+1+16) x = 38 + 243*a ∧ iterar (k+1+16) (x-1) = 38 + 243*a ∧
    ∀ i < k+1+16, iterar i x ≠ iterar i (x-1) := by
  have hx := repetir vuelta1 (k+1) x u h
  rw [Nat.one_mul,Nat.pow_succ',Nat.mul_assoc,v] at hx
  rw [Nat.pow_succ',Nat.mul_assoc] at h
  have b : 0 < x-1 := by
    cases k with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at h v; omega
    | succ k =>
      rw [Nat.pow_succ',Nat.mul_assoc] at h
      omega
  have hy := repetir vuelta1 k (T (x-1)) u (by unfold T; split <;> omega)
  rw [Nat.one_mul,v] at hy
  have ex : iterar (k+1) x = 30338 + 2^16*(3*a) := by omega
  have ey : iterar (k+1) (x-1) = 10112 + 2^16*a := by rw [abrir]; omega
  obtain ⟨lx,ly,d⟩ := salida a
  refine ⟨b,by omega,?_,?_,?_⟩
  · rw [sumar,ex]; exact lx
  · rw [sumar,ey]; exact ly
  · have f : iterar (k+1+15) x ≠ iterar (k+1+15) (x-1) := by
      rw [sumar (k+1) 15 x, sumar (k+1) 15 (x-1), ex, ey]
      exact d
    exact fun i hi => primera f i (by omega)

theorem paso35 (q : Nat) :
    let x := 21001404415 + 2^35*q
    iterar 35 x = 57542317418 + 3^23*q ∧
    iterar 35 (x-1) = 57542317418 + 3^23*q ∧
    ∀ i < 35, iterar i x ≠ iterar i (x-1) := by
  have f := racha (x := 21001404415 + 2^35*q) (u := 40057+65536*q) (k := 18)
    (a := 236799660+3^18*q) (by omega) (by omega)
  dsimp only
  obtain ⟨_,_,fx,fy,p⟩ := f
  change iterar 35 _ = _ at fx fy
  rw [fx,fy]
  exact ⟨by omega,by omega,p⟩


/- Al terminar s unos, el socio con descuento 2^h-1 queda en
   3^(s-h)*u-1. Los exponentes pares no añaden otra salida. -/
theorem escalon {u x s h : Nat} (hx : x+1 = 2^s*u) (he : h ≤ s) :
    iterar s (x+1-2^h) + 1 = 3^(s-h)*u := by
  have hu : 0 < u := by
    cases u with
    | zero => rw [Nat.mul_zero] at hx; omega
    | succ v => omega
  have par : ∀ (i m : Nat), iterar i (2^i*m) = m := by
    intro i m
    induction i with
    | zero => simp [iterar]
    | succ j ih =>
      rw [abrir, Nat.pow_succ', Nat.mul_assoc, paso (2^j*m) (by omega)]
      exact ih
  have f : x+1-2^h=2^h*(2^(s-h)*u-1) := by
    rw [hx,Nat.mul_sub,Nat.mul_one,← Nat.mul_assoc,← Nat.pow_add,
        Nat.add_sub_of_le he]
  have g : 0 < 2^(s-h)*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have a := repetir vuelta1 (s-h) (2^(s-h)*u-1) u (by omega)
  rw [Nat.one_mul] at a
  have b := sumar h (s-h) (x+1-2^h)
  rw [Nat.add_sub_of_le he,f,par] at b
  rw [f,b,a]

theorem dos {x y : Nat} (p : x%4 = 0) (e : x=3*y+2) :
    iterar 2 x = iterar 2 y := by
  rw [abrir,abrir 1 y,paso (x/2) (by omega),paso (y/2) (by omega),
    abrir,abrir 0 (y/2), paso (x/4) (by omega), paso (x/4) (by omega)]

theorem parejas {x u s h : Nat} (hx : x+1=2^s*u)
    (hu : u%2=1) (he : h+2≤s) (ph : h%2=0) :
    iterar (s+2) x = iterar (s+2) (x-1) ∨
    iterar (s+2) (x+1-2^(h+1)) = iterar (s+2) (x+1-2^(h+2)) := by
  have impar (j : Nat) : 3^j%2=1 := by
    induction j with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have v : 3^(h+2)%4=1 := by
    have a : ∀ k : Nat, 3^(2*k)%4=1 := by
      intro k
      induction k with
      | zero => decide
      | succ i ih => rw [Nat.mul_succ,Nat.pow_add]; omega
    rw [show h+2=2*((h+2)/2) by omega]
    exact a _
  have f := repetir vuelta1 s x u hx
  rw [Nat.one_mul] at f
  have par : iterar s x%2=0 := by
    have m:=impar s
    have b:=congrArg (fun n : Nat => n%2) f
    rw [Nat.mul_mod,m,hu] at b
    omega
  by_cases p : iterar s x%4=0
  · left
    have d:=escalon hx (show 1≤s by omega)
    rw [show x+1-2^1=x-1 by omega] at d
    rw [show s=1+(s-1) by omega] at f
    rw [Nat.pow_add,Nat.mul_assoc,←d,Nat.add_sub_of_le (show 1≤s by omega)] at f
    rw [sumar, sumar s 2 (x-1)]
    exact dos p (by omega)
  · right
    have a:=escalon hx (show h+1≤s by omega)
    have b:=escalon hx he
    have d:=congrArg (fun n : Nat => n%4) f
    have c : 3^s*u=3^(h+2)*(3^(s-(h+2))*u) := by
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le he]
    rw [c,←b,Nat.mul_mod,v,Nat.one_mul,Nat.mod_mod] at d
    rw [show s-(h+1) = 1+(s-(h+2)) by omega, Nat.pow_add 3, Nat.mul_assoc,←b] at a
    rw [sumar s 2, sumar s 2]
    apply dos <;> omega

#print axioms escalon
#print axioms parejas

#print axioms salida
#print axioms racha
#print axioms paso35
end VueltaVecina
