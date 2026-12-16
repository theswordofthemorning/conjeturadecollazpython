/- Todas las fibras dan el mismo conjunto de hojas al completar
   el primer regreso. El plazo restante se mide desde el destino. -/
import DosPasosRegreso
namespace ReinicioTotal
open Salidas VecinasPrefijo TerminalesHuella RetornoElegido
open RegresoTotal TramoGeneral EtiquetasRegreso

variable {a l p j r b u s t H : Nat}

theorem inicio (g : Inicio l a p) (h : Nat) :
    Hojas (2*p+h) (9*l+2) s ↔ Hojas h a s := by
  rw [cola,QuitarCuatro.hojas g,(previo g).1]
  exact ⟨fun v => v.elim (fun q => ⟨0,Nat.zero_le _,q⟩) id,Or.inr⟩

theorem impar (g : a%2=1) (h : Nat) : Hojas (1+h) a s ↔ Hojas h (T a) s := by
  constructor
  · rintro ⟨i,k,q⟩
    cases i with
    | zero => exact ⟨0,Nat.zero_le _,FechasTerminales.paso (FechasTerminales.impar g) q⟩
    | succ i =>
      rw [show i+1=1+i by omega,sumar 1] at q
      exact ⟨i,by omega,q⟩
  rintro ⟨i,k,q⟩
  exact ⟨1+i,by omega,by rw [sumar 1];exact q⟩

theorem racha (g : a+1=2^r*u) (h : Nat) :
    Hojas (r+h) a s ↔ Hojas h (iterar r a) s := by
  induction r generalizing a u with
  | zero => rw [Nat.zero_add];exact Iff.rfl
  | succ r ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at g
    have v : T a+1=2^r*(3*u) := by rw [Nat.mul_left_comm];unfold T;split <;> omega
    rw [show r+1=1+r by omega,Nat.add_assoc,impar (by omega),sumar 1]
    exact ih v

theorem fin (y : Bloque a j r b) :
    iterar r a=36*j+8 ∨ iterar r a=12*j+2 := by
  obtain ⟨_,k,u,g,_,v⟩ := y
  have x := Triangulo.racha r a u g
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · simp at v
    omega
  rw [Nat.pow_succ',Nat.mul_assoc] at v
  omega

theorem regreso (f : Primero l j t) : Hojas t (9*l+2) s ↔
    Hoja (8*j+1) s ∨ Hoja (9*j+2) s := by
  obtain ⟨r,b,a,p,g,y⟩ := RegresoTotal.caracterizacion.mp (show ∃ i, Primero l j i from ⟨_,f⟩)
  have k := (RetornoElegido.univoco f (RegresoTotal.fecha g y)).1
  have o := fin y
  obtain ⟨_,_,v,h,_,_⟩ := y
  rw [k,inicio g,racha h,DosPasosRegreso.union o]

theorem despues (f : Primero l j t) (g : t≤H) :
    Hojas H (9*l+2) s ↔ Hoja (8*j+1) s ∨ Hojas (H-t) (9*j+2) s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [cola,regreso f,f.2.1,Nat.add_sub_cancel_left]
  exact ⟨fun h => h.elim (fun a => a.imp_right (fun x => ⟨0,Nat.zero_le _,x⟩)) Or.inr,
    fun h => h.imp_left Or.inl⟩

theorem mismaFibra {i d : Nat} (f : Primero l j t) (g : Primero i j d) (h : Nat) :
    Hojas (t+h) (9*l+2) s ↔ Hojas (d+h) (9*i+2) s := by
  rw [despues f (by omega),despues g (by omega),Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

theorem incluye {i d : Nat} (f : Primero l j t) (g : Primero i j d) (a : d≤t)
    (k : d≤H) (w : Hojas H (9*l+2) s) : Hojas H (9*i+2) s := by
  obtain ⟨m,u,y⟩ := w
  have z : Hojas (t+(H-d)) (9*l+2) s := ⟨m,by omega,y⟩
  have r := (mismaFibra f g (H-d)).mp z
  rwa [show d+(H-d)=H by omega] at r

end ReinicioTotal
#print axioms ReinicioTotal.racha
#print axioms ReinicioTotal.regreso
#print axioms ReinicioTotal.despues
#print axioms ReinicioTotal.mismaFibra
#print axioms ReinicioTotal.incluye
