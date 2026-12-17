/- Comparar los dos mínimos truncados en M/2. El cero representa escape. -/
import CaminoMitad
namespace PrecioMitad
open VecinasPrefijo TechoTerminal MinimosTecho AristasMitad CaminoMitad FlechaLocal
open FuenteTerminal PrecioMinimo SaltoMinimo NacimientoTecho
variable {n M x a b m : Nat}

def Cifra (M x a : Nat) :=
  (Escapa M x ∧ a=0) ∨ (Menor M x a ∧ M<2*a)

theorem recorte (p : Cifra M x a) (q : Menor M x b) :
    (2*b≤M ∧ a=0) ∨ (M<2*b ∧ a=b) := by
  rcases p with ⟨⟨y,r,h⟩,rfl⟩|⟨v,g⟩
  · have := q.2 _ (.unir (.vuelta q.1) r)
    exact Or.inl ⟨by omega,rfl⟩
  have d := v.2 _ (.unir (.vuelta v.1) q.1)
  have e := q.2 _ (.unir (.vuelta q.1) v.1)
  exact Or.inr ⟨by omega,by omega⟩

theorem comparar (p : Cifra (24*n+16) (16*n+11) a) (q : Cifra (24*n+16) (18*n+13) b) :
    (Pierde (24*n+16) m ∧ 24*n+17<2*m) ↔ (a≠b ∧ m=max a b) := by
  have f : Fuente n (PrioridadR.inicial (16*n+11)) := PrioridadR.selector _ (by omega)
  have := (valor f).2
  have := antes f
  obtain ⟨i,r,u⟩ := menorDe (M:=24*n+16) (x:=PrioridadR.inicial (16*n+11))
    (by omega) (by omega)
  obtain ⟨j,s,v⟩ := menorDe (M:=24*n+16) (x:=18*n+13) (by omega) (by omega)
  have l := (TramoTecho.ruta (M:=24*n+16) (z:=0) (.base (by omega) (by omega)) f.1).1
  have g := recorte p (b:=i) ⟨.unir l r,u⟩
  have h := recorte q (b:=j) ⟨s,v⟩
  have d := decidir f rfl (a:=i) ⟨r,u⟩ (b:=j) ⟨s,v⟩
  constructor
  · rintro ⟨w,t⟩
    have k : i≠j := fun e => (PrecioMinimo.existe n).mp ⟨m,w⟩ (d.1.mpr e)
    have := PrecioMinimo.unico w (d.2 k)
    omega
  rintro ⟨l',w⟩
  have k := d.2 (by omega)
  rw [show max i j=m by omega] at k
  exact ⟨k,by omega⟩

end PrecioMitad
#print axioms PrecioMitad.recorte
#print axioms PrecioMitad.comparar
