/- Visita única al primer corte de reunión. El reloj del menor
   alcanza el máximo H+3 en una familia de plazos no acotados. -/
import RelojTardio
namespace RamaImpar.Tardia
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
attribute [local irreducible] iterar peso T

theorem soloPar {m j h p y : Nat} (a : Alcanza (h+1) p y m j)
    (b : 9*2^(h+1)<3^p) (r : y%3=1) :
    ∃ i, j=i+1 ∧ Alcanza h p (2*y) m i := by
  obtain ⟨v,w,c⟩ := a
  cases j with
  | zero =>
    rw [show peso 0 m=0 by simp [peso],Nat.sub_zero,Nat.pow_zero,Nat.one_mul] at c
    omega
  | succ i =>
    rw [(ultimo _ _).1] at v
    rw [(ultimo _ _).2] at w c
    rcases marcha (iterar i m) with ⟨d,e⟩|⟨d,e⟩
    · rw [d,Nat.add_zero (peso i m),Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ 2 h] at c
      exact ⟨i,rfl,by omega,by omega,by omega⟩
    · omega

theorem dosEntradas {m j h p y z : Nat} (a : Alcanza (h+1) (p+1) z m j)
    (b : 9*2^(h+1)<3^(p+1)) (u : 2*z=3*y+1) :
    ∃ i, j=i+1 ∧ (Alcanza h p y m i ∨ Alcanza h (p+1) (2*z) m i) := by
  obtain ⟨v,w,c⟩ := a
  cases j with
  | zero =>
    rw [show peso 0 m=0 by simp [peso],Nat.sub_zero,Nat.pow_zero,Nat.one_mul] at c
    omega
  | succ i =>
    rw [(ultimo _ _).1] at v
    rw [(ultimo _ _).2] at w c
    rcases marcha (iterar i m) with ⟨d,e⟩|⟨d,e⟩
    · rw [d,Nat.add_zero (peso i m),Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ 2 h] at c
      exact ⟨i,rfl,Or.inr ⟨by omega,by omega,by omega⟩⟩
    · rw [d,Nat.add_sub_add_right,Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ 2 h] at c
      exact ⟨i,rfl,Or.inl ⟨by omega,by omega,by omega⟩⟩

theorem coste (s : Nat) : 9*2^(21+s+1)<3^(16+s) := by
  rw [Nat.pow_succ,Nat.pow_add,Nat.pow_add 3]
  have a := Nat.pow_le_pow_left (by decide : 2≤3) s
  have b := Nat.two_pow_pos s
  omega

def Salida (t s q : Nat) := 2^s∣iterar 21 (origen t)+1 ∧
    iterar (21+s) (origen t)=4*q+2

theorem dosPares (x q : Nat) (v : x=12*q+8) :
    iterar 2 x=3*q+2 ∧ peso 2 x=0 := by
  have a : x%2=0 := by omega
  have b : x/2%2=0 := by omega
  simp [iterar,peso,T,a,b]
  omega

theorem parImpar (x q : Nat) (v : x=4*q+2) :
    iterar 2 x=3*q+2 ∧ peso 2 x=1 := by
  have a : x%2=0 := by omega
  have b : x/2%2=1 := by omega
  simp [iterar,peso,T,a,b]
  omega

theorem union {t s q : Nat} (a : Salida t s q) :
    iterar (21+s+2) (origen t)=3*q+2 ∧ peso (21+s+2) (origen t)=14+s+1 ∧
    iterar (24+s+2) (menor t)=3*q+2 ∧ peso (24+s+2) (menor t)=17+s := by
  obtain ⟨u,w,g⟩ := divide a.1
  have x := parImpar _ _ a.2
  rw [a.2] at g
  have y := dosPares _ q (by omega : iterar (24+s) (menor t)=12*q+8)
  rw [Salidas.sumar,sumaPesos,Salidas.sumar (24+s),sumaPesos (24+s),u,w,x.1,x.2,y.1,y.2]
  simp

theorem resto {t s q : Nat} (a : Salida t s q) : (2*q+1)%3=1 := by
  have c : iterar (21+s) (origen t)%3=2 := by
    rw [Salidas.sumar]
    cases s with
    | zero =>
      rw [iterar]
      rw [(sitios t).2.2.2,Nat.add_mod,Nat.mul_mod]
      rw [show 43046721%3=0 by decide,Nat.zero_mul]
    | succ s =>
      obtain ⟨k,h⟩ := a.1
      have u := unos h
      rw [Nat.pow_succ',Nat.mul_assoc] at u
      omega
  rw [a.2] at c
  omega

theorem anterior {t s q m j : Nat} (a : Salida t s q)
    (g : Alcanza (21+s+1) (16+s) (2*q+1) m j) :
    m=origen t ∧ j=21+s+1 := by
  obtain ⟨_,_,v⟩ := divide a.1
  rw [a.2] at v
  obtain ⟨i,u,c⟩ := soloPar g (coste s) (resto a)
  rw [show 2*(2*q+1)=iterar (21+s) (origen t) by rw [a.2]; omega] at c
  have := (cualquierRacha a.1).1 m i c
  omega

theorem exacta {t s q m j : Nat} (a : Salida t s q) (b : m<origen t)
    (g : Alcanza (21+s+2) (17+s) (3*q+2) m j) :
    m=menor t ∧ j=24+s+2 := by
  have z := coste s
  have y : 9*2^(21+s+1+1)<3^(16+s+1) := by
    rw [Nat.pow_succ 2 (21+s+1),Nat.pow_succ 3 (16+s)]
    omega
  rw [show 17+s=16+s+1 by omega] at g
  obtain ⟨i,h,c⟩ := dosEntradas g y (by omega : 2*(3*q+2)=3*(2*q+1)+1)
  rcases c with c|c
  · have := anterior a c
    omega
  obtain ⟨_,_,v⟩ := divide a.1
  rw [a.2] at v
  have l : 9*2^(21+s+1)<3^(16+s+1) := by rw [Nat.pow_succ]; omega
  obtain ⟨k,u,r⟩ := soloPar c l (by omega)
  rw [show 16+s+1=17+s by omega,
      show 2*(2*(3*q+2))=iterar (24+s) (menor t) by omega] at r
  have := (cualquierRacha a.1).2 _ _ r
  omega

theorem antes {t s q : Nat} (a : Salida t s q) {h : Nat}
    (l : h<23+s) : ¬Directa (origen t) h := by
  intro v
  have g := prolonga v (show h≤21+s+1 by omega)
  obtain ⟨m,j,p,b⟩ := directaOrigen g
  have x : iterar (21+s+1) (origen t)=2*q+1 := by
    rw [(ultimo _ _).1,a.2,T,if_pos (by omega)]
    omega
  have w : peso (21+s+1) (origen t)+2=16+s := by
    rw [(ultimo _ _).2,(divide a.1).1,a.2]
    omega
  rw [w,x] at b
  have := anterior a b
  omega

theorem primerEnlace {t s q : Nat} (a : Salida t s q) :
    Directa (origen t) (23+s) ∧
    ∀ m j, m<origen t →
      Alcanza (23+s) (peso (23+s) (origen t)+2) (iterar (23+s) (origen t)) m j →
      9*m=8*origen t+7 ∧ j=23+s+3 := by
  obtain ⟨x,y,z,w⟩ := union a
  rw [show 21+s+2=23+s by omega] at x y
  constructor
  · apply daDirecta
    refine ⟨menor t,24+s+2,by unfold menor; omega,by unfold menor origen; omega,?_⟩
    unfold Alcanza
    rw [z,x,y,w,show 14+s+1+2=17+s by omega,Nat.sub_self,Nat.pow_zero,Nat.mul_one,
        show 24+s+2=23+s+3 by omega,Nat.pow_add 2 (23+s) 3]
    exact ⟨rfl,Nat.le_refl _,by omega⟩
  · intro m j l b
    rw [x,y,show 14+s+1+2=17+s by omega,show 23+s=21+s+2 by omega] at b
    obtain ⟨e,h⟩ := exacta a l b
    unfold origen menor at *
    omega

#print axioms anterior
#print axioms exacta
#print axioms antes
#print axioms primerEnlace
end RamaImpar.Tardia
