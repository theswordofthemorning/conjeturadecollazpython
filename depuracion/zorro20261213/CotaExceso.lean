/- Cada mínimo de exceso proporciona un representante de ciclo
   bajo 9(M+1)/2, sin duplicados. -/
import CantidadCiclos
namespace CotaExceso
open Salidas PalabrasExcursion TechoTerminal MinimosTecho FronteraTecho
open PersistenciaTecho PuntosCiclicos
variable {k M h q L m : Nat}

theorem representante (a : 9*(M+1)≤2*2^h) (u : Exceso M m) :
    ∃ z, Copa.Junta m z ∧ Acotado (2^h) z := by
  obtain ⟨n,b,c,r⟩ := CierreTecho.indiceDe u
  have t : Copa.Junta (18*n+13) (27*n+20) := ⟨1,0,CierreTecho.paso n⟩
  refine ⟨27*n+20,TresUnos.trans (reunion r) t,CierreTecho.retorno c,?_⟩
  intro j
  have := CotaCiclo.tope c j
  omega

theorem exceso (a : 9*(M+1)≤2*2^h) (b : 3^q≤2^h) (g : 0<L)
    (u : Muchos k (Exceso M)) : k≤4^L+cota h q/L := by
  obtain ⟨f,p,t⟩ := u
  have w (i : Nat) : ∃ z, i<k → Copa.Junta (f i) z ∧ Acotado (2^h) z := by
    by_cases h : i<k
    · obtain ⟨z,o⟩ := representante a (p i h)
      exact ⟨z,fun _ => o⟩
    exact ⟨0,fun v => False.elim (h v)⟩
  let r (i : Nat) := Classical.choose (w i)
  have d (i : Nat) (s : i<k) : Copa.Junta (f i) (r i) ∧ Acotado (2^h) (r i) :=
    Classical.choose_spec (w i) s
  apply CantidadCiclos.cotaTotal b g k r (fun i s => (d i s).2)
  intro i j v y l
  have z := d i (by omega)
  obtain ⟨x,a,e⟩ := (d j y).1
  have o : Copa.Junta (r j) (f j) := ⟨a,x,e.symm⟩
  have := t i j (by omega) y (separa (p i (by omega)) (p j y)
    (TresUnos.trans z.1 (TresUnos.trans l o)))
  omega

end CotaExceso
#print axioms CotaExceso.representante
#print axioms CotaExceso.exceso
