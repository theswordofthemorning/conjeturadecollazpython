import InicioHuella
import SaltoPar

/- Para la salida por la derecha se agotan las dos preimágenes a dos
   pasos. El mismo umbral b se conserva al mirar el vecino 3X+2. -/
namespace HuellaPar
open Salidas RelojPar
variable {b X y u U j s D : ℕ}

theorem dos_atras (e : U%4=2) (r : U%3=2) (l : y<T U)
    (q : iterar D y=iterar 2 U) :
    ∃ d, D=d+2 ∧ (iterar d y=U ∨ iterar d y=3*U+2) := by
  rcases D with _|(_|d)
  · simp only [iterar] at q
    unfold T at q l
    split_ifs at q l <;> omega
  · simp only [iterar] at q
    unfold T at q l
    split_ifs at q l <;> omega
  · refine ⟨d,rfl,?_⟩
    rw [sumar d 2] at q
    simp only [iterar] at q
    unfold T at q
    split_ifs at q <;> omega

theorem rama (h : 2≤s) (p : X+1=2^s*u) (r : u%2=1)
    (c : iterar s X%4=2) (l : b≤X) :
    cita b X (s+2) ↔ cita b X s ∨ cita b (3*X+2) s := by
  have n := nudo h p r
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤s by omega)
  rw [add_comm 1 i] at p c n ⊢
  have a := vecinos p
  have z := (dos_saltos a.1 a.2 n.1).2 c
  constructor
  · rintro ⟨y,D,m,t,q⟩
    rw [sumar (i+1) 2] at q
    obtain ⟨d,_,g⟩ := dos_atras c n.2.1 (lt_of_lt_of_le t (l.trans n.2.2)) q
    rcases g with w|w
    · exact Or.inl ⟨_,_,m,t,w⟩
    · exact Or.inr ⟨_,_,m,t,w.trans a.2.symm⟩
  · rintro (⟨y,D,m,t,q⟩|⟨y,D,m,t,q⟩)
    · exact ⟨y,D+2,m,t,by rw [sumar D 2,sumar (i+1) 2,q]⟩
    · exact ⟨y,D+2,m,t,by rw [sumar D 2,sumar (i+1) 2,q,←z]⟩

theorem posible (l : b≤X) (q : 2^s∣X+1) :
    cita b X s ↔ ∃ j≤s, acceso b X j := by
  refine ⟨ida l q,?_⟩
  rintro ⟨i,h,a⟩
  obtain ⟨y,D,p,u,r⟩ := vuelta (dvd_trans (pow_dvd_pow 2 h) q) a
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨y,D+k,p,u,by rw [sumar D k,sumar i k,r]⟩

theorem salidas (h : 2≤s) (p : X+1=2^s*u) (r : u%2=1)
    (c : iterar s X%4=2) (l : b≤X) :
    cita b X (s+2) ↔ (∃ j≤s, acceso b X j) ∨ (∃ j≤s, acceso b (3*X+2) j) := by
  have k : 3*X+2+1=2^s*(3*u) := by rw [mul_left_comm,←p];omega
  rw [rama h p r c l,posible l ⟨u,p⟩,
    posible (show b≤3*X+2 by omega) ⟨_,k⟩]

#print axioms dos_atras
#print axioms rama
#print axioms posible
#print axioms salidas
end HuellaPar
