import CodexBEntorno

/- Codex B · El orden por precio describe todas las derrotas que se
   pueden ver con un techo fijo en proporción al origen levantado. -/
namespace CodexBPrecioTecho
open Filter CodexBEntorno CodexBLlegadaAcotada CodexBPotencialCaja Salidas Reinicios
variable {a b c d q x y z C i j K : ℕ}

def Mejora (x j z i : ℕ) : Prop :=
  2^i*3^peso j x<2^j*3^peso i z ∨
  (2^i*3^peso j x=2^j*3^peso i z ∧ z<x)

def Pierde (x j : ℕ) : Prop :=
  ∃ z i, 0<z ∧ iterar i z=iterar j x ∧ Mejora x j z i

def Visita (x j b : ℕ) : Prop :=
  ∃ y i, 0<y ∧ y<x ∧ iterar i y=iterar j x ∧ Dentro b i y

def Cita (x j b : ℕ) : Prop := Dentro b j x ∧ Visita x j b

theorem prolonga (h : Pierde x j) (l : j≤K) : Pierde x K := by
  obtain ⟨z,i,p,e,v⟩ := h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨z,i+r,p,by rw [sumar,e,sumar],?_⟩
  have t : 0<2^r*3^peso r (iterar j x) := by positivity
  unfold Mejora
  rw [Cota.sumaPeso,Cota.sumaPeso,e,pow_add,pow_add,pow_add,pow_add]
  rw [mul_mul_mul_comm (2^i) (2^r),mul_mul_mul_comm (2^j) (2^r)]
  rcases v with m|⟨m,k⟩
  · exact Or.inl (Nat.mul_lt_mul_of_pos_right m t)
  · exact Or.inr ⟨by rw [m],k⟩

theorem menor (e : 3^peso i z*c=3^peso j x*q) (f : z+2^i*c<x+2^j*q)
    (w : 3^peso i z*x<q) : Mejora x j z i := by
  have a : 2^i*3^peso j x*q=3^peso i z*(2^i*c) := by rw [mul_assoc,←e];ring
  have u : 2^i*3^peso j x≤2^j*3^peso i z := by
    by_contra! t
    have h := Nat.mul_le_mul_right q t
    have v := Nat.mul_le_mul_left (3^peso i z) f.le
    linarith only [h,v,w,a,Nat.zero_le (3^peso i z*z)]
  rcases u.eq_or_lt with l|l
  · refine Or.inr ⟨l,?_⟩
    have g : 2^i*c=2^j*q := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<3^peso i z by positivity)
      rw [←a,l];ring
    omega
  · exact Or.inl l

theorem revierte (p : 0<x) (h : Visita (x+2^j*q) j b)
    (s : b≤C*(3^peso j x*q)) (l : 3^tritos (iterar j x) C ∣ q)
    (u : 3^tritos (iterar j x) C*x<q) : Pierde x j := by
  obtain ⟨y,i,_,g,e,t⟩ := h
  rw [(alzar _ _ _).1] at e
  have v : 0<q := by omega
  obtain ⟨_,z,c,h,_,r,_,m,a,w⟩ := corta (BasesPadres.positivo _ _ p)
    (by positivity) s e t (dvd_mul_of_dvd_right l _)
  rw [r] at g
  exact ⟨z,i,h,m,menor a g ((Nat.mul_le_mul_right x
    (Nat.pow_le_pow_right (by decide) w.le)).trans_lt u)⟩

theorem necesaria (p : 0<x) (j C : ℕ) :
    ∀ᶠ d in cerca, Visita (x+d) j (C*(x+d)) → Pierde x j := by
  let A := C*(x+2^j)
  let H := tritos (iterar j x) A
  have s := dos j
  refine (s.divide.and ((cociente s).eventually
    (((tres H).divide).and (alto (3^H*x))))).mono ?_
  rintro d ⟨r,l,t⟩ h
  let q := d/2^j
  have a : 0<q := by unfold q;omega
  have g : d=2^j*q := (Nat.mul_div_cancel' r).symm
  rw [g] at h
  refine revierte p h (C:=A) ?_ l t
  have b : x+2^j*q≤(x+2^j)*q := by
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ a) _
  exact (Nat.mul_le_mul_left C b).trans (by
    rw [←mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity)))

end CodexBPrecioTecho

#print axioms CodexBPrecioTecho.prolonga
#print axioms CodexBPrecioTecho.menor
#print axioms CodexBPrecioTecho.revierte
#print axioms CodexBPrecioTecho.necesaria
