import CodexBFormulaUniversal
import PrecioLibre
import CodexBPrecioTecho

/- Codex B · Un pase de precio en el centro equivale a una
   derrota física en cada fila positiva, al mismo presupuesto
   de impares. No se pide que el centro sea el menor representante. -/
namespace CodexBPrecioDeFila
open Salidas Reinicios CodexBDistanciaPotencias CodexBMenorPaso CodexBElegidaPorFila
open CodexBPrecioTecho PrecioLibre
attribute [local irreducible] T iterar peso
variable {x A y B z w j i d p u n : ℕ}

def PierdePaso (z w x A : ℕ) :=
  ∃ y B, Ruta z w y B ∧ B≤A ∧ (B=A → y<x)

def Admisible (w n : ℕ) := (Separa w ∧ 0<n) ∨ w<3*n

def Menor (x j u : ℕ) :=
  ∃ y d, 0<y ∧ y<x ∧ iterar d y=iterar j x ∧ peso d y≤peso j x+u

theorem pase_iff (g : Ruta z w x A) :
    PierdePaso z w x A ↔ ¬Elegida z w x A := by
  constructor
  · rintro ⟨y,B,h,l,u⟩ t
    have e := le_antisymm l (t.2.1 y B h)
    subst B
    exact (u rfl).not_ge (t.2.2 _ h)
  intro h
  obtain ⟨m,C,t⟩ := existe z w
  refine ⟨m,C,t.1,t.2.1 _ _ g,?_⟩
  intro e
  subst C
  exact (t.2.2 _ g).lt_of_ne (by rintro rfl;exact h t)

theorem gana (f : Admisible w n) (h : Elegida z w x A) (g : Ruta z w y B) :
    x+A*n<y+B*n ∨ (x=y ∧ A=B) := by
  rcases f with ⟨s,v⟩|v
  · exact punto s h g v
  rcases (h.2.1 _ _ g).eq_or_lt with e|e
  · subst B
    rcases (h.2.2 _ g).eq_or_lt with t|t
    · exact .inr ⟨t,rfl⟩
    exact .inl (Nat.add_lt_add_right t _)
  have b := Nat.mul_le_mul_right n (show A+1≤B from e)
  rw [add_mul,one_mul] at b
  have a := CodexBVentajaInicial.ventaja h g
  exact .inl (by omega)

theorem decide_fila (g : Ruta z w x A) (f : Admisible w n) :
    PierdePaso z w x A ↔ ∃ y B, Ruta z w y B ∧ y+B*n<x+A*n := by
  rw [pase_iff g]
  constructor
  · intro t
    obtain ⟨m,C,h⟩ := existe z w
    exact ⟨m,C,h.1,(gana f h g).resolve_right (by rintro ⟨rfl,rfl⟩;exact t h)⟩
  rintro ⟨y,B,h,l⟩ t
  exact (gana f t h).elim (fun e=>l.not_ge e.le) (by rintro ⟨rfl,rfl⟩;exact l.ne rfl)

theorem producto (l : p≤w+u) : 2^d*3^(w+u-p)*3^p=2^d*3^w*3^u := by
  rw [mul_assoc,←pow_add,Nat.sub_add_cancel l,pow_add,mul_assoc]

theorem orden (l : p≤w+u) :
    precio j w d p x y ↔
    2^d*3^(w+u-p)≤2^j*3^u ∧ (2^d*3^(w+u-p)=2^j*3^u → y<x) := by
  have m : 2^j*3^u*3^p=2^j*3^p*3^u := by ring
  have v := producto (d:=d) l
  constructor
  · rintro ⟨h,f⟩
    constructor
    · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<3^p)
      rw [v,m]
      exact Nat.mul_le_mul_right _ h
    intro e
    apply f
    apply Nat.mul_right_cancel (by positivity : 0<3^u)
    rw [←v,e,m]
  rintro ⟨h,f⟩
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<3^u)
    rw [←v,←m]
    exact Nat.mul_le_mul_right _ h
  intro e
  apply f
  apply Nat.mul_right_cancel (by positivity : 0<3^p)
  rw [v,e,m]

theorem precio_centro :
    pase j (peso j x) u x (iterar j x) ↔
      PierdePaso (iterar j x) (peso j x+u) x (2^j*3^u) := by
  constructor
  · rintro ⟨d,y,e,l,r⟩
    exact ⟨y,_,⟨d,e,l,rfl⟩,(orden l).mp r⟩
  rintro ⟨y,B,⟨d,e,l,rfl⟩,t⟩
  exact ⟨d,y,e,l,(orden l).mpr t⟩

theorem desde (x j u : ℕ) :
    Ruta (iterar j x) (peso j x+u) x (2^j*3^u) :=
  ⟨j,rfl,by omega,by rw [Nat.add_sub_cancel_left]⟩

theorem traslado (f : Admisible (peso j x+u) n) :
    pase j (peso j x) u x (iterar j x) ↔ Menor (x+2^j*3^u*n) j u := by
  have a : 0<n := by rcases f with q|q;exact q.2;omega
  rw [precio_centro,decide_fila (desde _ _ _) f]
  obtain ⟨r,s⟩ := alzar j x (3^u*n)
  rw [←mul_assoc,←mul_assoc,←pow_add] at r
  rw [←mul_assoc] at s
  unfold Menor
  rw [r,s]
  constructor
  · rintro ⟨y,B,t,l⟩
    have p := positiva t
    obtain ⟨d,h,w,_⟩ := sube t n
    exact ⟨_,d,by positivity,l,h,w⟩
  rintro ⟨y,d,_,l,h,w⟩
  have t : Ruta (iterar j x+3^(peso j x+u)*n) (peso j x+u) y (2^d*3^(peso j x+u-peso d y)) :=
    ⟨d,h,w,rfl⟩
  obtain ⟨v,e,b⟩ := baja t
  exact ⟨_,_,b,by rw [←e];exact l⟩

end CodexBPrecioDeFila
#print axioms CodexBPrecioDeFila.pase_iff
#print axioms CodexBPrecioDeFila.gana
#print axioms CodexBPrecioDeFila.decide_fila
#print axioms CodexBPrecioDeFila.orden
#print axioms CodexBPrecioDeFila.precio_centro
#print axioms CodexBPrecioDeFila.traslado
