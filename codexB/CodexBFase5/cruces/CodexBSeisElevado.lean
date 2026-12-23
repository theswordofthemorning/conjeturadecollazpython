import CodexBPlazoEnFila

/- Codex B · Con los dos relojes hasta N y para cada fecha i del
   origen, perder por precio en x es exactamente poder reunirse con
   un menor desde x+6^N*n, para cualquier n positivo. Sólo enteros. -/
namespace CodexBSeisElevado
open Salidas Reinicios CodexBPlazoEnFila CodexBTrazo
attribute [local irreducible] T iterar peso
variable {x y D i d n k : ℕ}

def Precio (x i D : ℕ) := ∃ y d, 0<y ∧ d≤D ∧ iterar d y=iterar i x ∧
    CodexBPrecioTecho.Mejora x i y d
def Fisica (x i D : ℕ) := ∃ y d, 0<y ∧ y<x ∧ d≤D ∧ iterar d y=iterar i x
def paso (x i D : ℕ) := 2^i*3^(D-peso i x)

theorem positiva (a : 0<x) (e : iterar d y=iterar i x) : 0<y := by
  by_contra! h
  have b (v : ℕ) : iterar v 0=0 := by
    induction v with
    | zero => rw [iterar]
    | succ v ih => rw [iterar,show T 0=0 by rw [T];rfl,ih]
  have t := BasesPadres.positivo i x a
  rw [←e,Nat.eq_zero_of_le_zero h,b] at t
  omega

theorem centro (a : 0<x) (l : i≤D) :
    Precio x i D ↔ Pierde D (iterar i x) D x (paso x i D) := by
  have e := (cota i x).trans l
  have k (d y : ℕ) (h : d≤D) :
      CodexBPrecioTecho.Mejora x i y d ↔
      2^d*3^(D-peso d y)≤paso x i D ∧ (2^d*3^(D-peso d y)=paso x i D → y<x) := by
    have t : peso d y≤peso i x+(D-peso i x) := by rw [Nat.add_sub_of_le e];exact (cota _ _).trans h
    have s := CodexBPrecioDeFila.orden (x:=x) (y:=y) (j:=i) (d:=d) t
    rw [Nat.add_sub_of_le e] at s
    rw [paso,←s,PrecioLibre.precio,CodexBPrecioTecho.Mejora]
    omega
  constructor
  · rintro ⟨y,d,_,p,t,g⟩
    exact ⟨_,_,⟨d,p,t,(cota _ _).trans p,rfl⟩,(k d y p).mp g⟩
  rintro ⟨y,B,⟨d,u,t,_,rfl⟩,g⟩
  exact ⟨_,_,positiva a t,u,t,(k d y u).mpr g⟩

theorem mueve (a : 0<x) (l : i≤D) (f : D<3*n) :
    Precio x i D ↔ Fisica (x+paso x i D*n) i D := by
  have v := (cota i x).trans l
  have p : Lista D (iterar i x) D x (paso x i D) := ⟨i,l,rfl,v,rfl⟩
  have b := (alzar i x (3^(D-peso i x)*n)).1
  rw [←mul_assoc,←mul_assoc,←pow_add,Nat.add_sub_of_le v] at b
  rw [centro a l,traduce p f,Fisica,paso,b]
  exact ⟨fun ⟨y,d,u,g,s,t,_⟩=>⟨y,d,u,g,s,t⟩,
    fun ⟨y,d,u,g,s,t⟩=>⟨y,d,u,g,s,t,(cota d y).trans s⟩⟩

theorem facil (a : 0<x) (g : 3^peso i x<2^i) (h : 3^peso i x≤k) (D : ℕ) :
    Precio x i D ∧ Fisica (x+2^i*k) i D := by
  have t := BasesPadres.positivo i x a
  have u : iterar i x<x+3^peso i x := by
    have l := Nat.mod_lt x (by positivity : 0<2^i)
    have e := Nat.mod_add_div x (2^i)
    have q : x<2^i*(x/2^i+1) := by rw [mul_add,mul_one];omega
    have v := CodexBResiduoTrazo.tamano q
    have w := Nat.mul_le_mul_right (x/2^i) g.le
    rw [mul_add,mul_one] at v
    omega
  have s := Nat.mul_le_mul_right k (show 3^peso i x+1≤2^i from g)
  rw [add_mul,one_mul] at s
  constructor
  · exact ⟨_,0,t,Nat.zero_le _,by rw [iterar],.inl (by rw [peso,pow_zero,pow_zero,one_mul,mul_one];exact g)⟩
  exact ⟨_,0,BasesPadres.positivo i _ (show 0<x+2^i*k by omega),
    by rw [(alzar _ _ _).1];omega,Nat.zero_le _,by rw [iterar]⟩

theorem exacta (a : 0<x) (l : i≤D) (p : 0<n) :
    Precio x i D ↔ Fisica (x+6^D*n) i D := by
  have h := (cota i x).trans l
  have e : 6^D*n=2^i*(3^D*(2^(D-i)*n)) := by
    rw [show (6:ℕ)=2*3 by decide,mul_pow,mul_left_comm (2^i),←mul_assoc (2^i),
        ←pow_add,Nat.add_sub_of_le l];ring
  rcases lt_or_ge (3^peso i x) (2^i) with g|g
  · have z := facil a g (k:=3^D*(2^(D-i)*n))
      ((Nat.pow_le_pow_right (by decide) h).trans (Nat.le_mul_of_pos_right _ (by positivity))) D
    rw [e]
    exact ⟨fun _=>z.2,fun _=>z.1⟩
  let t := 3^peso i x*(2^(D-i)*n)
  have b : 2^D≤t := by
    have w := Nat.mul_le_mul_right (2^(D-i)*n) g
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le l] at w
    exact (Nat.le_mul_of_pos_right _ p).trans w
  have v : 6^D*n=paso x i D*t := by
    rw [e,paso,mul_assoc]
    unfold t
    rw [←mul_assoc (3^(D-peso i x)),←pow_add,Nat.sub_add_cancel h]
  have r : D<2^D := Nat.lt_two_pow_self
  rw [v]
  exact mueve a l (by omega)

end CodexBSeisElevado
#print axioms CodexBSeisElevado.centro
#print axioms CodexBSeisElevado.mueve
#print axioms CodexBSeisElevado.facil
#print axioms CodexBSeisElevado.exacta
