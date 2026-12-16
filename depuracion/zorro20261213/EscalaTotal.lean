/- Los prefijos de cualquier longitud en una misma fibra forman una cadena
   por inclusión. El nivel puede subir sin que aparezca ninguna hoja nueva. -/
import AntesTotal
namespace EscalaTotal
open Salidas VecinasPrefijo TerminalesHuella RetornoElegido
open RegresoTotal TramoGeneral AntesTotal

variable {a l p j r b s H i k n : Nat}

def Nivel (j k s : Nat) :=
  if k=0 then j%3=2 ∧ FuenteTerminal.Fuente (j/3) s
  else if k=1 then Hoja (8*j+1) s
  else Hoja (8*j+1) s ∨ Hojas (k-2) (9*j+2) s

def rango (p r b H : Nat) :=
  let i := min r (H-2*p)
  if 2*p+(r+2)≤H then 2+(H-(2*p+(r+2)))
  else if 2<r-i+b then 0 else if b=0 ∧ r-i≤1 then 2 else 1

theorem crece (g : k≤n) (x : Nivel j k s) : Nivel j n s := by
  unfold Nivel at *
  split at x
  · have u := FechasTerminales.paso (FuenteTerminal.ramaR (j/3)) x.2
    rw [show 24*(j/3)+17=8*j+1 by omega] at u
    split
    · exact x
    split
    · exact u
    exact Or.inl u
  rw [if_neg (by omega : n≠0)]
  split at x
  · split
    · exact x
    exact Or.inl x
  rw [if_neg (by omega : n≠1)]
  rcases x with u|⟨i,v,y⟩
  · exact Or.inl u
  exact Or.inr ⟨i,by omega,y⟩

theorem lectura (g : Inicio l a p) (v : Bloque a j r b) :
    Hojas H (9*l+2) s ↔ Nivel j (rango p r b H) s := by
  unfold rango
  dsimp only
  split
  · rename_i h
    rw [ReinicioTotal.despues (RegresoTotal.fecha g v) h]
    unfold Nivel
    rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
  rename_i h
  rw [posicion g v (by omega)]
  have u := acortar v (Nat.min_le_left r (H-2*p))
  split
  · rename_i d
    exact larga u d
  rename_i d
  rw [corta u (by omega)]
  split
  · rename_i e
    simp [e.1,e.2,Nivel,cero]
  rename_i e
  change _ ↔ Hoja (8*j+1) s
  exact ⟨fun w => w.elim id (fun y => (e ⟨y.1,y.2.1⟩).elim),Or.inl⟩

theorem existe {t : Nat} (g : Primero l j t) (H : Nat) :
    ∃ k, ∀ s, Hojas H (9*l+2) s ↔ Nivel j k s := by
  obtain ⟨r,b,a,p,u,v⟩ := RegresoTotal.caracterizacion.mp ⟨_,g⟩
  exact ⟨rango p r b H,fun _ => lectura u v⟩

theorem cadena {t d : Nat} (f : Primero l j t) (g : Primero i j d) (H K : Nat) :
    (∀ s, Hojas H (9*l+2) s → Hojas K (9*i+2) s) ∨
    (∀ s, Hojas K (9*i+2) s → Hojas H (9*l+2) s) := by
  obtain ⟨k,x⟩ := existe f H
  obtain ⟨n,y⟩ := existe g K
  rcases Nat.le_total k n with u|u
  · exact Or.inl fun s w => (y s).mpr (crece u ((x s).mp w))
  exact Or.inr fun s w => (x s).mpr (crece u ((y s).mp w))

end EscalaTotal
#print axioms EscalaTotal.crece
#print axioms EscalaTotal.lectura
#print axioms EscalaTotal.cadena
