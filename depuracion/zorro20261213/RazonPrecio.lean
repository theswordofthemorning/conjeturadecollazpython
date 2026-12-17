/- El censo de mínimos por debajo de X es la diferencia exacta
   entre terminales hasta X y pérdidas a precio no mayor que M. -/
import DominioTernario
namespace RazonPrecio
open TechoTerminal MinimosTecho EmparejarFuente PrecioMinimo SaltoMinimo
open FuenteTerminal NacimientoTecho PersistenciaTecho CoberturaPrecio
variable {n k M x y : Nat}

theorem cuenta (b : x≤M) :
    Minimo M x ↔ Nodo x ∧ ¬∃ n, 24*n+17≤M ∧ Pierde (24*n+16) x := by
  constructor
  · intro p
    refine ⟨⟨p.1,terminal p⟩,?_⟩
    rintro ⟨n,g,_,y,r,t⟩
    exact Nat.not_le.mpr t (p.2.2 _ (ampliar g r))
  rintro ⟨p,g⟩
  refine ⟨p.1,b,fun y r => Nat.le_of_not_lt fun t => ?_⟩
  have m : Minimo x x :=
    ⟨p.1,Nat.le_refl _,fun a u => Nat.le_of_eq ((aislado p.2 u).mp rfl).symm⟩
  obtain ⟨H,v,w,h⟩ := hallar m r t
  cases H with
  | zero => omega
  | succ H =>
    have z := (exacto (by omega : x≤H)).mp h
    obtain ⟨n,e,_⟩ := SaltoMinimo.indice z
    subst H
    exact g ⟨n,w,z⟩

theorem inyectiva (p : Pierde (24*n+16) x) (q : Pierde (24*k+16) x) : n=k := by
  obtain ⟨⟨a,r,v⟩,b⟩ := (exacto p.1.2.1).mpr p
  obtain ⟨⟨y,s,t⟩,d⟩ := (exacto q.1.2.1).mpr q
  have := b _ _ s t
  have := d _ _ r v
  omega

theorem ramas (p : Pierde (24*n+16) x) :
    ∃ s a b, Fuente n s ∧ FlechaLocal.Menor (24*n+16) s a ∧
      FlechaLocal.Menor (24*n+16) (18*n+13) b ∧ a≠b ∧ x=max a b := by
  have v := (PrecioMinimo.existe n).mp ⟨x,p⟩
  have f : Fuente n (PrioridadR.inicial (16*n+11)) := PrioridadR.selector _ (by omega)
  have := (valor f).2
  have := antes f
  obtain ⟨a,r,u⟩ := menorDe (M:=24*n+16) (x:=PrioridadR.inicial (16*n+11)) (by omega) (by omega)
  obtain ⟨b,t,q⟩ := menorDe (M:=24*n+16) (x:=18*n+13) (by omega) (by omega)
  have d := FlechaLocal.decidir f rfl (a:=a) (b:=b) ⟨r,u⟩ ⟨t,q⟩
  exact ⟨_,a,b,f,⟨r,u⟩,⟨t,q⟩,fun w => v (d.1.mpr w),
    unico p (precio f rfl v r u t q)⟩

theorem cota (p : Pierde (24*n+16) x) : 4*x≤3*(24*n+17)+1 := by
  obtain ⟨s,a,b,f,r,t,_,e⟩ := ramas p
  have := antes f
  have := r.2 _ (.vuelta r.1)
  have := t.2 _ (.vuelta t.1)
  omega

end RazonPrecio
#print axioms RazonPrecio.cuenta
#print axioms RazonPrecio.inyectiva
#print axioms RazonPrecio.ramas
#print axioms RazonPrecio.cota
