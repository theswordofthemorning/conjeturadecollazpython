/- La única manera de crear una componente de exceso es activar
   la flecha de índice n dentro de su antigua componente. -/
import ProyeccionTecho
namespace NacimientoTecho
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal TechoTerminal MinimosTecho
open TramoTecho FronteraTecho CicloTecho PersistenciaTecho ProyeccionTecho

def Nace (M m : Nat) := Exceso (M+1) m ∧ ∀ a, Exceso M a → ¬Red (M+1) m a
def Cierre (n : Nat) := ∃ s, Fuente n s ∧ Red (24*n+16) s (18*n+13)
variable {x y M m a b s n : Nat}

theorem antes (f : Fuente n s) : s≤16*n+11 :=
  RelojFuente.limite (by omega) f.1

theorem origen (u : Exceso (M+1) m) : m≤M := by
  have a := u.1.1
  obtain ⟨n,f⟩ := corresponde (by omega) (terminal u.1) (by omega)
  have b := antes f
  have c : 24*n+17≤M+1 := Nat.le_of_not_lt (fun v =>
    u.2 ⟨m,.base (by omega) u.1.2.1,n,f,v⟩)
  omega

theorem previa (u : Nace M m) (r : Red (M+1) m x) (b : x≤M) :
    ∃ n s, 24*n+17=M+1 ∧ Fuente n s ∧ Red M x s := by
  have g := (limites r).2.2.1
  have l : ¬Copa.Llega x := by
    intro v
    obtain ⟨j,t⟩ := (mismoFin r).mpr v
    have := permanente u.1 j
    have := u.1.1.1
    omega
  obtain ⟨a,p,h⟩ := minimo (.base g b) l
  have y := Red.unir r (ampliar (Nat.le_succ _) p)
  have e : ConFuente M a := Classical.byContradiction fun q => u.2 a ⟨h,q⟩ y
  obtain ⟨s,v,n,f,d⟩ := e
  have z : 24*n+17≤M+1 := Nat.le_of_not_lt (fun t =>
    u.1.2 ⟨s,.unir y (ampliar (Nat.le_succ _) v),n,f,t⟩)
  exact ⟨n,s,by omega,f,.unir p v⟩

theorem determina (u : Nace M m) :
    ∃ n s, M=24*n+16 ∧ Fuente n s ∧ Red M m s ∧ Red M s (18*n+13) := by
  have g := u.1.1.1
  obtain ⟨n,s,b,f,h⟩ := previa u (.base (by omega) u.1.1.2.1) (origen u.1)
  have p := puente (ampliar (Nat.le_succ _) h) f (by omega)
  obtain ⟨k,t,a,v,r⟩ := previa u p (by omega)
  rw [show k=n by omega] at v
  rw [← unica f v] at r
  exact ⟨n,s,by omega,f,h,.vuelta r⟩

theorem unicaNueva (u : Nace M a) (v : Nace M b) : a=b := by
  obtain ⟨n,s,h,f,r,_⟩ := determina u
  obtain ⟨k,t,g,q,w,_⟩ := determina v
  rw [show k=n by omega] at q
  rw [← unica f q] at w
  exact distintas u.1 v.1 (Red.unir r (.vuelta w))

theorem nace (f : Fuente n s) (r : Red M s (18*n+13)) (e : M=24*n+16) :
    ∃ m, Nace M m ∧ Red M m s := by
  have c : Cerrada M s := ⟨n,f,by omega⟩
  have h : Interna M := by
    intro k t b v
    rw [show k=n by omega] at v ⊢
    rwa [← unica f v]
  have q := (limites r).2.1
  obtain ⟨m,p,l⟩ := minimoDe c r
  have t : Minimo (M+1) m := by
    refine ⟨l.1,by have := l.2.1; omega,?_⟩
    intro y a
    by_cases b : y≤M
    · exact l.2.2 _ (ProyeccionTecho.conservar h a l.2.1 b)
    have := l.2.1
    omega
  refine ⟨m,⟨⟨t,?_⟩,?_⟩,.vuelta p⟩
  · rintro ⟨a,w,k,v,d⟩
    have z : a≤M := by
      have b := (limites w).2.2.2
      have y := (valor v).2
      omega
    have j := Red.unir p (ProyeccionTecho.conservar h w l.2.1 z)
    have o := distinta c ⟨k,v,by omega⟩ j
    subst a
    have := indice f v
    omega
  intro a u w
  have j := ProyeccionTecho.conservar h w l.2.1 u.1.2.1
  exact u.2 ⟨s,.vuelta (.unir p j),c⟩

theorem criterio (M : Nat) : (∃ m, Nace M m) ↔ ∃ n, M=24*n+16 ∧ Cierre n := by
  constructor
  · rintro ⟨m,u⟩
    obtain ⟨n,s,h,f,_,r⟩ := determina u
    exact ⟨n,h,s,f,by rwa [← h]⟩
  rintro ⟨n,rfl,s,f,r⟩
  obtain ⟨m,u,_⟩ := nace f r rfl
  exact ⟨m,u⟩

end NacimientoTecho
#print axioms NacimientoTecho.determina
#print axioms NacimientoTecho.unicaNueva
#print axioms NacimientoTecho.nace
#print axioms NacimientoTecho.criterio
