/- Se eligen las tres últimas discrepancias de dos recorridos. -/
import TresTramos
namespace Camaleonas.Doble
open Salidas
variable {x y n s p : ℕ}

theorem persiste (hn : iterar n x≠iterar n y) (hp : p≤n) : iterar p x≠iterar p y := by
  intro h
  apply hn
  rw [←Nat.add_sub_of_le hp,sumar,sumar,h]

theorem lugar (hs : s<desacuerdos n x y) :
    ∃ i, i<n ∧ desacuerdos i x y=s ∧ desacuerdos (i+1) x y=s+1 := by
  induction n with
  | zero => simp [desacuerdos,ventajas] at hs
  | succ n ih =>
    by_cases hv : s<desacuerdos n x y
    · obtain ⟨i,hi,hu,he⟩ := ih hv
      exact ⟨i,by omega,hu,he⟩
    have hh : desacuerdos 1 (iterar n x) (iterar n y)≤1 := by
      simp only [desacuerdos,ventajas,ventaja]
      split <;> split <;> omega
    rw [desacuerdos_suma] at hs
    exact ⟨n,by omega,by omega,by rw [desacuerdos_suma]; omega⟩

theorem primero (hs : desacuerdos n x y=s+1) :
    ∃ a r, n=a+1+r ∧ Corte a x y ∧ desacuerdos (a+1) x y=1 ∧
      desacuerdos r (salir a x) (salir a y)=s := by
  obtain ⟨a,ha,hz,he⟩ := lugar (show 0<desacuerdos n x y by omega)
  have hl : n=a+1+(n-(a+1)) := by omega
  rw [hl,desacuerdos_suma] at hs
  refine ⟨a,_,hl,⟨hz,?_⟩,he,by unfold salir; omega⟩
  rw [desacuerdos_suma,hz] at he
  simp only [desacuerdos,ventajas,ventaja] at he
  split at he <;> split at he <;> omega

theorem ultimos (hs : desacuerdos n x y=s+3) (hn : iterar n x≠iterar n y) :
    ∃ p a b c, n=p+1+a+1+b+1+c ∧
      desacuerdos p x y=s ∧ desacuerdos (p+1+a+1+b) x y=s+2 ∧
      Lectura a b c (iterar (p+1) x) (iterar (p+1) y) := by
  obtain ⟨p,hp,hz,he⟩ := lugar (show s<desacuerdos n x y by omega)
  have hl : n=p+1+(n-(p+1)) := by omega
  rw [hl,desacuerdos_suma] at hs
  let u := iterar (p+1) x
  let v := iterar (p+1) y
  obtain ⟨a,r,hr,h1,hi,h2⟩ := primero
    (show desacuerdos (n-(p+1)) u v=1+1 by unfold u v; omega)
  obtain ⟨b,c,hc,h3,_,h4⟩ := primero (s:=0) h2
  refine ⟨p,a,b,c,by omega,hz,?_,h1,h3,h4,?_⟩
  · rw [show p+1+a+1+b=p+1+(a+1+b) by omega,desacuerdos_suma,he,desacuerdos_suma]
    rw [hi,show desacuerdos b (iterar (a+1) u) (iterar (a+1) v)=0 from h3.comunes]
  · unfold salir
    rw [←sumar,←sumar,←sumar,←sumar]
    exact persiste hn (by omega)

#print axioms ultimos
end Camaleonas.Doble
