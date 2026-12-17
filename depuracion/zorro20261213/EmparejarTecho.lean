/- Emparejamiento restringido a las activaciones hasta M. -/
import EscapeFuente
namespace EmparejarTecho
open TechoTerminal MinimosTecho SaltoMinimo PrecioMinimo FuenteTerminal
open EmparejarFuente CadenaFuente PersistenciaTecho
variable {x y z w M N i j n : Nat}

def Activa (M x y : Nat) := ∃ n, Fuente n x ∧ Pierde (24*n+16) y ∧ 24*n+17≤M
def Ruta : Nat → Nat → Nat → Nat → Prop
  | _,0,x,y => x=y
  | M,i+1,x,y => ∃ z, Activa M x z ∧ Ruta M i z y
def Circuito (M x : Nat) := ∃ i, Ruta M (i+1) x x

theorem par (p : Activa M x y) : Par x y := by
  obtain ⟨n,f,t,_⟩ := p
  exact ⟨n,f,t⟩

theorem red (p : Activa M x y) : Red M x y := by
  obtain ⟨n,f,t,h⟩ := p
  exact ampliar h (junta f t)

theorem entrada (p : Nodo x) (r : Red M x y) (b : y<x) : ∃ s, Activa M s x := by
  obtain ⟨s,⟨n,f,t⟩,_⟩ := previa p r b
  exact ⟨s,n,f,t,((exacto t.1.2.1).mpr t).2 M y r b⟩

theorem sale (p : Activa M x y) : ∃ z, Red M y z ∧ z<y := by
  obtain ⟨n,_,⟨_,z,r,b⟩,v⟩ := p
  exact ⟨z,ampliar v r,b⟩

theorem pasos (p : Ruta M i x y) : Pasos i x y := by
  induction i generalizing x with
  | zero => exact p
  | succ i ih =>
    obtain ⟨z,a,t⟩ := p
    exact ⟨z,par a,ih t⟩

theorem recorrer (p : Ruta M i x y) (q : Red M y z) : Red M x z := by
  induction i generalizing x with
  | zero => change x=y at p; rwa [p]
  | succ i ih =>
    obtain ⟨w,r,t⟩ := p
    exact .unir (red r) (ih t)

theorem sumar (p : Ruta M i x y) (q : Ruta M j y z) : Ruta M (i+j) x z := by
  induction i generalizing x with
  | zero =>
    change x=y at p
    rwa [Nat.zero_add,p]
  | succ i ih =>
    obtain ⟨a,b,c⟩ := p
    rw [Nat.succ_add]
    exact ⟨a,b,ih c⟩

theorem crecer (p : Ruta M i x y) (b : M≤N) : Ruta N i x y := by
  induction i generalizing x with
  | zero => exact p
  | succ i ih =>
    obtain ⟨a,⟨n,f,t,h⟩,c⟩ := p
    exact ⟨a,⟨n,f,t,by omega⟩,ih c⟩

theorem cortar (p : Ruta M i x y) (q : Ruta M j x z) (u : i≤j) :
    Ruta M (j-i) y z := by
  induction i generalizing x j with
  | zero =>
    change x=y at p
    rwa [Nat.sub_zero,← p]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨a,b,c⟩ := p
      obtain ⟨d,e,f⟩ := q
      rw [← destino (par b) (par e)] at f
      rw [Nat.add_sub_add_right]
      exact ih c f (by omega)

theorem ultima (p : Ruta M (i+1) x y) : ∃ z, Ruta M i x z ∧ Activa M z y := by
  induction i generalizing x with
  | zero =>
    obtain ⟨a,t,h⟩ := p
    change a=y at h
    exact ⟨x,rfl,h ▸ t⟩
  | succ i ih =>
    obtain ⟨a,t,h⟩ := p
    obtain ⟨z,u,v⟩ := ih h
    exact ⟨z,⟨a,t,u⟩,v⟩

theorem sinSalida (f : Cerrada M x) (u : Activa M x y) : False := by
  obtain ⟨n,g,h⟩ := f
  obtain ⟨k,t,_,b⟩ := u
  have := FuenteTerminal.indice g t
  omega

end EmparejarTecho
#print axioms EmparejarTecho.entrada
#print axioms EmparejarTecho.sale
#print axioms EmparejarTecho.pasos
#print axioms EmparejarTecho.cortar
#print axioms EmparejarTecho.sinSalida
