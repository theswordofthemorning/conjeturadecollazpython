/- La activación que completa un circuito toma el mínimo
   de la componente de su propia fuente. -/
import CadenaTecho
namespace PrecioCircuito
open TechoTerminal MinimosTecho EmparejarFuente EmparejarTecho FuenteTerminal
open PrecioMinimo SaltoMinimo NacimientoTecho
variable {M x y z m s n i : Nat}

theorem volver (f : Fuente n s) (e : M=24*n+16) (p : Ruta (M+1) i x s) :
    ∃ j, Ruta M j x s := by
  induction i generalizing x with
  | zero => exact ⟨0,p⟩
  | succ i ih =>
    obtain ⟨a,⟨k,g,t,b⟩,q⟩ := p
    by_cases v : k=n
    · subst k
      exact ⟨0,unica g f⟩
    obtain ⟨j,r⟩ := ih q
    exact ⟨j+1,a,⟨k,g,t,by omega⟩,r⟩

theorem coincide (f : Fuente n s) (e : M=24*n+16) (u : Pierde M m) :
    Circuito (M+1) s ↔ Red M s m := by
  have a : Activa (M+1) s m := ⟨n,f,by rw [← e]; exact u,by omega⟩
  constructor
  · rintro ⟨i,y,t,h⟩
    rw [← destino (par a) (par t)] at h
    obtain ⟨j,v⟩ := volver f e h
    have b := antes f
    have c := (valor f).2
    exact .vuelta (recorrer v (.base (by omega) (by omega)))
  intro r
  obtain ⟨j,p⟩ := CadenaTecho.cerrada f (by omega) r u.1.2.2
  exact ⟨j,m,a,crecer p (Nat.le_succ _)⟩

theorem mayor (f : Fuente n s) (e : M=24*n+16)
    (p : Red M s x) (g : ∀ a, Red M x a → x≤a)
    (q : Red M (18*n+13) y) (h : ∀ a, Red M y a → y≤a) :
    Circuito (M+1) s ↔ y<x := by
  by_cases v : Cierre n
  · have z := (cierra f).mpr v
    obtain ⟨t,d,r⟩ := v
    rw [← unica f d,← e] at r
    have b := g y (.unir (.vuelta p) (.unir r q))
    constructor
    · rintro ⟨_,a,u,_⟩
      exact False.elim (z.2 a (par u))
    omega
  have u := precio f e v p g q h
  rw [coincide f e u]
  constructor
  · intro t
    have b := u.1.2.2 x (.unir (.vuelta t) p)
    have a : x≠y := by
      rintro rfl
      apply v
      subst M
      exact ⟨s,f,.unir p (.vuelta q)⟩
    omega
  intro b
  rwa [show max x y=x by omega]

theorem precio (f : Fuente n s) (e : M=24*n+16) (u : Pierde M m)
    (c : Circuito (M+1) s) :
    Primero (M+1) m ∧ (∀ x, Red M s x → m≤x) ∧ ∃ i, Ruta M i m s := by
  have r := (coincide f e u).mp c
  exact ⟨(exacto u.1.2.1).mpr u,fun x t => u.1.2.2 _ (.unir (.vuelta r) t),
    CadenaTecho.cerrada f (by omega) r u.1.2.2⟩

end PrecioCircuito
#print axioms PrecioCircuito.volver
#print axioms PrecioCircuito.coincide
#print axioms PrecioCircuito.mayor
#print axioms PrecioCircuito.precio
