import CodexBTrazo

/- Codex B · Misma fecha, mismo peso y mismo destino. Se conserva
   la igualdad al desplazar los dos orígenes y al avanzar el reloj. -/
namespace CodexBMismoPaso
open Salidas Reinicios
variable {x y z i j k d e p q a b n : ℕ}

def Igual (d x y : ℕ) := iterar d x=iterar d y ∧ peso d x=peso d y

theorem refl (x d : ℕ) : Igual d x x := ⟨rfl,rfl⟩
theorem sim (g : Igual d x y) : Igual d y x := ⟨g.1.symm,g.2.symm⟩
theorem trans (g : Igual d x y) (h : Igual d y z) : Igual d x z :=
  ⟨g.1.trans h.1,g.2.trans h.2⟩

theorem despues (g : Igual d x y) (l : d≤e) : Igual e x y := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Igual,sumar,sumar,Cota.sumaPeso,Cota.sumaPeso,g.1,g.2]
  exact ⟨rfl,rfl⟩

theorem mueve (g : Igual d x y) (b : ℕ) : Igual d (x+2^d*b) (y+2^d*b) := by
  rw [Igual,(alzar _ _ _).1,(alzar _ y _).1,(alzar _ _ _).2,(alzar _ y _).2,g.1,g.2]
  exact ⟨rfl,rfl⟩

def Afin (p q x y : ℕ) := ∃ d t,
  iterar d (x+3^p*t)=iterar d (y+3^q*t) ∧
  p+peso d (x+3^p*t)=q+peso d (y+3^q*t)

theorem permuta (g : Afin p q x y) : Afin q p y x := by
  obtain ⟨d,t,h,u⟩ := g
  exact ⟨d,t,h.symm,u.symm⟩

theorem levanta (x p t d b : ℕ) :
    iterar d (x+3^p*(t+2^d*b))=
      iterar d (x+3^p*t)+3^(p+peso d (x+3^p*t))*b ∧
    peso d (x+3^p*(t+2^d*b))=peso d (x+3^p*t) := by
  rw [show x+3^p*(t+2^d*b)=x+3^p*t+2^d*(3^p*b) by ring,
    add_comm p (peso _ _),pow_add,mul_assoc]
  exact alzar _ _ _

theorem antes (d t : ℕ)
    (h : Afin (p+peso d (x+3^p*t)) (q+peso d (y+3^q*t))
      (iterar d (x+3^p*t)) (iterar d (y+3^q*t))) : Afin p q x y := by
  obtain ⟨i,b,a,g⟩ := h
  obtain ⟨mx,nx⟩ := levanta x p t d b
  obtain ⟨my,ny⟩ := levanta y q t d b
  refine ⟨d+i,t+2^d*b,?_,?_⟩
  · rw [sumar,sumar,mx,my]
    exact a
  rw [Cota.sumaPeso,Cota.sumaPeso,mx,my,nx,ny,←add_assoc,←add_assoc]
  exact g

theorem impar (p : ℕ) : 3^p%2=1 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [pow_succ];omega

theorem elige (p x a : ℕ) : ∃ t, (x+3^p*t)%8=a%8 := by
  have f : (3^p*3^p)%8=1 := by
    induction p with
    | zero => rfl
    | succ p ih => rw [pow_succ,show 3^p*3*(3^p*3)=9*(3^p*3^p) by ring];omega
  refine ⟨3^p*(8+a-x%8),?_⟩
  rw [←mul_assoc,Nat.add_mod,Nat.mul_mod,f,one_mul]
  omega

end CodexBMismoPaso

#print axioms CodexBMismoPaso.despues
#print axioms CodexBMismoPaso.mueve
#print axioms CodexBMismoPaso.antes
#print axioms CodexBMismoPaso.elige

