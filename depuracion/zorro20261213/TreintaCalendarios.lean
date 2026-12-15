/- Compilar después de generar TreintaExtremos.lean en un directorio temporal. -/
import FechaAlterna
import TreintaExtremos
namespace RamaImpar.Extremos
open Salidas Reinicios
set_option maxRecDepth 60000
set_option maxHeartbeats 7000000

theorem treintaFechas {f : Fila} (l : f ∈ treinta) (t : Nat) :
    let n := N f t
    ∃ a z, iterar f.h n+1=2^a*(3*z) ∧ z%2=1 ∧
      (if plena f then Tardia.Primera n (f.h+a+2)
       else if iterar (f.h+a) n%4=0 then Forzada n (M f t) (f.h+a+2)
       else ¬Directa n (f.h+a+2)) := by
  have g := List.all_eq_true.mp validas _ l
  simp only [Bool.and_eq_true] at g
  have d := g.1
  simp only [revisa,Bool.and_eq_true,decide_eq_true_eq] at d
  obtain ⟨⟨⟨_,_,pp,e,_⟩,_⟩,_⟩ := d
  have w : 0<W f := by unfold W; omega
  have h := (traslada e w (by omega) t).1.1
  rw [←show iterar f.h (N f t)=X f+3^W f*t from (alzarNueve _ _ _).1] at h
  obtain ⟨y,u⟩ := (show 3∣iterar f.h (N f t)+1 by omega)
  obtain ⟨a,z,v,o⟩ := Cimas.quita (show 0<y by omega)
  rw [v,Nat.mul_left_comm] at u
  exact ⟨a,z,u,o,calendario g.1 g.2 u o⟩

#print axioms treintaFechas
end RamaImpar.Extremos
