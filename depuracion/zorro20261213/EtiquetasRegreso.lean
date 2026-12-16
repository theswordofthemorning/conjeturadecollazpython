/- Al llegar a la fecha de primer regreso queda una sola etiqueta
   adicional a las del nuevo origen. -/
import HojasFuente
import RetornoElegido
namespace EtiquetasRegreso
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal IndiceTerminal
open RelojFuente HojasFuente FechasTerminales RetornoElegido

variable {n s l d x t b H i : Nat}

theorem une (x t i : Nat) : Hojas (i+1) x t ↔ Hojas i x t ∨ Hoja (T (iterar i x)) t := by
  constructor
  · rintro ⟨j,e,y⟩
    by_cases h : j≤i
    · exact Or.inl ⟨j,h,y⟩
    rw [show j=i+1 by omega,sumar] at y
    exact Or.inr y
  rintro (⟨j,e,y⟩|y)
  · exact ⟨j,by omega,y⟩
  exact ⟨i+1,by omega,by rw [sumar]; exact y⟩

theorem quieta (x t i : Nat) (p : ¬Nueva (iterar i x)) :
    Hojas (i+1) x t ↔ Hojas i x t :=
  ⟨quitar p,fun h => (une _ _ _).mpr (Or.inl h)⟩

theorem cola (x t i H : Nat) :
    Hojas (i+H) x t ↔ Hojas i x t ∨ Hojas H (iterar i x) t := by
  constructor
  · rintro ⟨j,e,y⟩
    by_cases h : j≤i
    · exact Or.inl ⟨j,h,y⟩
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i≤j)
    rw [sumar] at y
    exact Or.inr ⟨a,by omega,y⟩
  rintro (⟨j,e,y⟩|⟨j,e,y⟩)
  · exact ⟨j,by omega,y⟩
  exact ⟨i+j,by omega,by rw [sumar]; exact y⟩

theorem ampliar (r : Reloj s n d)
    (a : s=6*l+1) : iterar d (9*l+2)=24*n+17 := by
  obtain ⟨v,e,o,f⟩ := r
  rw [Nat.pow_add,Nat.mul_comm (2^d),Nat.mul_assoc] at e
  rw [Nat.pow_add,Nat.mul_comm (3^d),Nat.mul_assoc] at f
  have y := Triangulo.racha d (9*l+2) (6*v) (by rw [Nat.mul_left_comm];omega)
  rw [Nat.mul_left_comm] at y
  omega

theorem doble (r : Reloj s n d) (a : s=3*l) :
    iterar d (9*l+2)=2*(24*n+17)+1 := by
  obtain ⟨v,e,o,f⟩ := r
  rw [Nat.pow_add,Nat.mul_comm (2^d),Nat.mul_assoc] at e
  rw [Nat.pow_add,Nat.mul_comm (3^d),Nat.mul_assoc] at f
  have y := Triangulo.racha d (9*l+2) (12*v) (by rw [Nat.mul_left_comm];omega)
  rw [Nat.mul_left_comm] at y
  omega

theorem una (q : Indice s l) (r : Reloj s n d) (p : Fuente n s)
    (a : s=6*l+1) (u : d≤H) (v : H≤d+2) :
    Hojas H (9*l+2) t ↔ t=s ∨ Hoja (18*n+13) t := by
  have b := ampliar r a
  have e : ¬Nueva (iterar d (9*l+2)) := unoCuatro (by omega)
  have j : ¬Nueva (iterar (d+1) (9*l+2)) := by
    rw [sumar,b]
    change ¬Nueva (T (24*n+17))
    have y : T (24*n+17)=36*n+26 := by unfold T;split <;> omega
    exact par (by omega) (by omega)
  have z : Hojas d (9*l+2) t ↔ t=s ∨ Hoja (18*n+13) t := by
    simpa using prefijo (t:=t) q p r (Nat.le_refl d)
  rcases (show H=d ∨ H=d+1 ∨ H=d+2 by omega) with rfl|rfl|rfl
  · exact z
  · rw [quieta _ _ _ e,z]
  rw [quieta _ _ _ j,quieta _ _ _ e,z]

theorem dos (q : Indice s l) (r : Reloj s n d) (p : Fuente n s)
    (a : s=3*l) (u : d+1≤H) (v : H≤d+4) :
    Hojas H (9*l+2) t ↔ t=s ∨ Hoja (27*n+20) t := by
  have b := doble r a
  have e : iterar (d+1) (9*l+2)=72*n+53 := by
    rw [sumar,b]
    change T (2*(24*n+17)+1)=_
    unfold T;split <;> omega
  have f : iterar (d+2) (9*l+2)=108*n+80 := by
    rw [show d+2=d+1+1 by omega,sumar (d+1),e]
    change T (72*n+53)=_
    unfold T;split <;> omega
  have h : iterar (d+3) (9*l+2)=54*n+40 := by
    rw [show d+3=d+2+1 by omega,sumar (d+2),f]
    change T (108*n+80)=_
    unfold T;split <;> omega
  have y : Hojas (d+1) (9*l+2) t ↔ t=s ∨ Hoja (27*n+20) t := by
    have g := HojasFuente.union (t:=t) p (show Entrada (iterar d (9*l+2)) n 0 by
      simpa using fecha (inicial q r) (Nat.le_refl d))
    have w := (prefijo (t:=t) q p r (Nat.le_refl d))
    have o := FechasTerminales.impar (by omega : (18*n+13)%2=1)
    rw [b,show 2*(24*n+17)+1=16*(3*n+2)+3 by omega] at g
    have z : T (18*n+13)=27*n+20 := by unfold T;split <;> omega
    rw [z] at o
    rw [une,b,show 2*(24*n+17)+1=16*(3*n+2)+3 by omega,tercera,g,w,
      show 6*(3*n+2)+1=18*n+13 by omega,z]
    have := FechasTerminales.paso (s:=t) o
    simp only [true_and, eq_self]
    constructor
    · rintro ((v|v)|((v|v)|v))
      · exact Or.inl v
      · exact Or.inr (this v)
      · exact Or.inl v
      · exact Or.inr (this v)
      exact Or.inr v
    rintro (v|v)
    · exact Or.inl (Or.inl v)
    exact Or.inr (Or.inr v)
  have c := quieta (9*l+2) t (d+1) (unoCuatro (by omega))
  have j := quieta (9*l+2) t (d+2) (par (by omega) (by omega))
  have k := quieta (9*l+2) t (d+3) (par (by omega) (by omega))
  rcases (show H=d+1 ∨ H=d+2 ∨ H=d+3 ∨ H=d+4 by omega) with rfl|rfl|rfl|rfl
  · exact y
  · exact c.trans y
  · exact j.trans (c.trans y)
  exact k.trans (j.trans (c.trans y))

theorem fechaCompleta (q : Indice s l) (r : Reloj s n d) (p : Fuente n s)
    (h : Primero l (3*n+2) i) :
    Hojas i (9*l+2) t ↔ t=s ∨ Hoja (27*n+20) t := by
  rcases fechas q r with ⟨a,w⟩|⟨a,w⟩
  · have := (univoco h w).1
    exact dos q r p a (by omega) (by omega)
  have e := (univoco h w).1
  have z : T (iterar (d+2) (9*l+2))=27*n+20 := by
    have := w.2.1
    rw [show d+3=d+2+1 by omega,sumar (d+2) 1] at this
    change T (iterar (d+2) (9*l+2))=_ at this
    omega
  have g := FechasTerminales.impar (by omega : (18*n+13)%2=1)
  rw [show T (18*n+13)=27*n+20 by unfold T;split <;> omega] at g
  rw [show i=d+2+1 by omega,une,una q r p a (by omega) (by omega),z]
  constructor
  · rintro ((b|b)|b)
    · exact Or.inl b
    · exact Or.inr (FechasTerminales.paso g b)
    exact Or.inr b
  rintro (b|b)
  · exact Or.inl (Or.inl b)
  exact Or.inr b

theorem despues (q : Indice s l) (r : Reloj s n d) (p : Fuente n s)
    (h : Primero l (3*n+2) i) (u : i≤H) :
    Hojas H (9*l+2) t ↔ t=s ∨ Hojas (H-i) (27*n+20) t := by
  have z : iterar i (9*l+2)=27*n+20 := by have := h.2.1;omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [cola,fechaCompleta q r p h,z,show i+j-i=j by omega]
  constructor
  · rintro ((v|v)|v)
    · exact Or.inl v
    · exact Or.inr ⟨0,Nat.zero_le _,v⟩
    exact Or.inr v
  rintro (v|v)
  · exact Or.inl (Or.inl v)
  exact Or.inr v

#print axioms una
#print axioms dos
#print axioms fechaCompleta
#print axioms despues
end EtiquetasRegreso
