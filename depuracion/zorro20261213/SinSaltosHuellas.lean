/- Los contactos no sólo se comparan. Toda etapa estrictamente
   menor aparece completa a una fecha del lado que llegó más lejos. -/
import OrdenHuellas
namespace OrdenHuellas
open Salidas TerminalesHuella FuenteTerminal RedHuellas RaicesGrafo
open HojasComunes SumideroTerminal
variable {L H i j z x y : Nat}

theorem sinSaltos (a : Miembro L H z x) (b : Miembro L H z y)
    (p : Incluida (Huella (Red L H z) x i) (Huella (Red L H z) y j)) :
    ∃ k, k≤j ∧ Huella (Red L H z) x i = Huella (Red L H z) y k := by
  let A := Huella (Red L H z) x i
  by_cases q : Incluida (Huella (Red L H z) y j) A
  · exact ⟨j,Nat.le_refl _,funext fun t => propext ⟨p t,q t⟩⟩
  have r : ∃ l, l≤j ∧ ¬Cabe A (iterar l y) := by
    apply Classical.byContradiction
    intro h
    apply q
    rintro t (u|⟨l,v,w⟩)
    · exact .inl u
    exact (show Cabe A (iterar l y) from Classical.byContradiction fun g => h ⟨l,v,g⟩) t w
  obtain ⟨l,m,g⟩ := r
  obtain ⟨k,u,f,v⟩ := minimo (P:=fun h => ¬Cabe A (iterar h y)) g
  cases k with
  | zero => exact False.elim (f (fun t w => .inl (inicial b t w)))
  | succ k =>
    let C := Huella (Red L H z) y k
    have d : Incluida C A := by
      rintro t (e|⟨i,h,o⟩)
      · exact .inl e
      exact (show Cabe A (iterar i y) from Classical.byContradiction
        (v i (by omega))) t o
    refine ⟨k,by omega,funext fun t => propext ⟨?_,d t⟩⟩
    rintro (e|⟨i',h,o⟩)
    · exact .inl e
    apply Classical.byContradiction
    intro fuera
    have sx : ¬Cabe C (iterar i' x) := fun e => fuera (e t o)
    have sy : ¬Cabe C (iterar (k+1) y) := fun e => f (fun s z => d s (e s z))
    obtain ⟨n,s,o1,h1,u1,v1,_⟩ := sale (ComponenteTerminal.admitePos a.1)
      (fun t z => .inl (inicial a t z)) sx
    obtain ⟨m,w,o2,h2,u2,_,v2⟩ := sale (ComponenteTerminal.admitePos b.1)
      (fun t z => .inl (inicial b t z)) sy
    have c := HojasComunes.constante o1 h1 elegir
    have enlace := HojasComunes.red selector c (.unir a.2.vuelta b.2)
      (fun _ r => .inl (.unir a.2 r))
    have eq := unico o2 h2 (((u1 _ c).symm.trans (enlace.trans (u2 _ c))).mp .fin)
    subst w
    have eq := indice o2 o1
    subst m
    apply f
    intro r l
    rcases v2 (fun j g _ e => .inr ⟨j,by omega,e⟩) r l with z|z
    · exact d r z
    obtain ⟨i'',h',t'⟩ := v1 _ z
    exact .inr ⟨i'',by omega,t'⟩

end OrdenHuellas
#print axioms OrdenHuellas.sinSaltos
