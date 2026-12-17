/- Las componentes que ya tienen exceso se conservan separadas al
   ampliar el techo. Su mínimo puede disminuir. -/
import CicloTecho
import ReduccionTres
namespace PersistenciaTecho
open Salidas VecinasPrefijo TerminalesHuella PrioridadR PesoFlechas ListaTerminales
open TechoTerminal MinimosTecho TramoTecho FronteraTecho CicloTecho
variable {M N m a b s x y : Nat}

theorem ampliar (g : M≤N) (p : Red M x y) : Red N x y := by
  induction p with
  | base a b => exact .base a (Nat.le_trans b g)
  | baja a b h => exact .baja a (Nat.le_trans b g) h
  | vuelta _ ih => exact .vuelta ih
  | unir _ _ ih ij => exact .unir ih ij

theorem reunion (p : Red M x y) : Copa.Junta x y := by
  induction p with
  | base => exact ⟨0,0,rfl⟩
  | baja _ _ h => exact junta h
  | vuelta _ ih =>
    obtain ⟨i,j,h⟩ := ih
    exact ⟨j,i,h.symm⟩
  | unir _ _ ih ij => exact TresUnos.trans ih ij

theorem imagen (h : Exceso M m) (i : Nat) : Red M m (inicial (iterar i m)) := by
  have a := h.1.1
  have g : 0<m := by omega
  have r := (ruta (z:=0) (.base g h.1.2.1) (selector _ g).1).1
  exact (frontera (p:=I m 0) r (PeriodoTerminal.avanzar g 0 i)).resolve_right h.2

theorem separa (u : Exceso M a) (v : Exceso M b) (e : Copa.Junta a b) : a=b := by
  obtain ⟨i,j,r⟩ := e
  have h := imagen u i
  rw [r] at h
  have y := Red.unir h (.vuelta (imagen v j))
  exact Nat.le_antisymm (u.1.2.2 _ y) (v.1.2.2 _ (.vuelta y))

theorem sinFuente (u : Exceso M m) (g : M≤N) : ¬ConFuente N m := by
  rintro ⟨s,r,f⟩
  have v := limites r
  obtain ⟨i,j,_,p⟩ := (transporte f r).mpr (caracter f v.2.2.1) 0
  have h := (ruta (z:=0) (.base v.1 u.1.2.1) (selector _ v.1).1).1
  have w := (frontera (p:=I m i) h (quitar p)).resolve_right u.2
  obtain ⟨n,t,b⟩ := f
  exact u.2 ⟨s,w,n,t,by omega⟩

theorem continua (u : Exceso M m) (g : M≤N) : ∃ a, Red N m a ∧ Exceso N a ∧ a≤m := by
  have c := u.1.1
  have f : ¬Copa.Llega m := by
    rintro ⟨j,t⟩
    have := permanente u j
    omega
  obtain ⟨a,r,h⟩ := minimo (.base (by omega : 0<m) (Nat.le_trans u.1.2.1 g)) f
  refine ⟨a,r,⟨h,?_⟩,h.2.2 _ (.vuelta r)⟩
  rintro ⟨s,p,v⟩
  exact sinFuente u g ⟨s,.unir r p,v⟩

theorem distintas (u : Exceso M a) (v : Exceso M b) (r : Red N a b) : a=b :=
  separa u v (reunion r)

end PersistenciaTecho
#print axioms PersistenciaTecho.separa
#print axioms PersistenciaTecho.sinFuente
#print axioms PersistenciaTecho.continua
#print axioms PersistenciaTecho.distintas
