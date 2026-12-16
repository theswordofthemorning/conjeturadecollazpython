/- Un prefijo que aún no ha regresado se lee en una sola fecha.
   Queda la misma ficha con una racha impar más corta. -/
import RelojTotal
namespace AntesTotal
open Salidas VecinasPrefijo TerminalesHuella RetornoElegido
open RegresoTotal TramoGeneral EtiquetasRegreso

variable {a l p j r b u s t H i : Nat}

theorem acortar (v : Bloque a j r b) (h : i≤r) :
    Bloque (iterar i a) j (r-i) b := by
  obtain ⟨q,y,u,g,o,k⟩ := v
  have z := TerminalesHuella.tres (n:=r) (u:=u) (by omega)
  rw [show r=i+(r-i) by omega,Nat.pow_add,Nat.mul_assoc] at g
  have w := Triangulo.racha i _ _ g
  rw [Nat.mul_left_comm] at w
  rw [show r+b=r-i+b+i by omega,Nat.pow_add,Nat.mul_assoc] at k
  refine ⟨?_,y,3^i*u,w,TramoGeneral.impar o i,k⟩
  rw [show u=3*(u/3) by omega,Nat.mul_left_comm (3^i),Nat.mul_left_comm (2^(r-i))] at w
  omega

theorem cero (x : Nat) : Hojas 0 x s ↔ Hoja x s := by
  constructor
  · rintro ⟨i,g,v⟩
    rwa [show i=0 by omega] at v
  exact fun h => ⟨0,Nat.le_refl _,h⟩

theorem posicion (g : Inicio l a p) (v : Bloque a j r b) (h : H<2*p+(r+2)) :
    Hojas H (9*l+2) s ↔ Hoja (iterar (min r (H-2*p)) a) s := by
  by_cases k : H<2*p
  · rw [show min r (H-2*p)=0 by omega]
    change _ ↔ Hoja a s
    constructor
    · rintro ⟨i,y,w⟩
      exact (QuitarCuatro.hojas g).mp ⟨i,by omega,w⟩
    rintro ⟨u,z⟩
    exact ⟨0,Nat.zero_le _,(QuitarCuatro.inicial (Or.inl z) g).mpr u,z⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*p≤H by omega)
  rw [ReinicioTotal.inicio g,Nat.add_sub_cancel_left]
  by_cases q : i≤r
  · obtain ⟨_,_,u,e,_,_⟩ := v
    rw [show r=i+(r-i) by omega,Nat.pow_add,Nat.mul_assoc] at e
    rw [Nat.min_eq_right q,← Nat.add_zero i,ReinicioTotal.racha e,cero,Nat.add_zero]
  have x := ReinicioTotal.fin v
  obtain ⟨_,_,u,e,_,_⟩ := v
  rw [Nat.min_eq_left (by omega : r≤i),show i=r+1 by omega,ReinicioTotal.racha e]
  have z : ¬FechasTerminales.Nueva (iterar 0 (iterar r a)) := by
    change ¬FechasTerminales.Nueva (iterar r a)
    exact FechasTerminales.par (by omega) (by omega)
  rw [quieta _ _ 0 z,cero]

theorem corta (v : Bloque a j r b) (h : r+b≤2) :
    Hoja a s ↔ Hoja (8*j+1) s ∨ (b=0 ∧ r≤1 ∧ Hoja (9*j+2) s) := by
  by_cases k : r+b=2
  · rcases (RelojTotal.larga v (d:=0) k).2.2 with ⟨x,y⟩|⟨x,y⟩
    · change a=_ at y
      rw [y,DosPasosRegreso.doble]
      simp [show ¬r≤1 by omega]
    change a=_ at y
    simp [x,y]
  rcases RelojTotal.corta v (by omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · simp [DosPasosRegreso.treintaSeis]
  · simp [DosPasosRegreso.veinticuatro]
  simp [DosPasosRegreso.doce]

theorem larga (v : Bloque a j r b) (h : 2<r+b) :
    Hoja a s ↔ j%3=2 ∧ FuenteTerminal.Fuente (j/3) s := by
  obtain ⟨z,q,_⟩ := RelojTotal.larga v (show r+b=(r+b-3+1)+2 by omega)
  obtain ⟨w,u⟩ := hay (show 0<16*(j/3)+11 by omega)
  have y : FuenteTerminal.Fuente (j/3) w := u
  constructor
  · intro g
    rw [HojasFuente.primera y q g]
    exact ⟨by omega,y⟩
  rintro ⟨_,f⟩
  have := v.1
  obtain ⟨t,i⟩ := hay (show 0<a by omega)
  rwa [← HojasFuente.primera f q i]

end AntesTotal
#print axioms AntesTotal.acortar
#print axioms AntesTotal.posicion
#print axioms AntesTotal.corta
#print axioms AntesTotal.larga
